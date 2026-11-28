module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram281_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30328_29_gram327_run0 : Option (Grid 12) := box30328_29_gram327_run0Rows.map Grid.ofRows
private theorem box30328_29_gram327_run0_eq : (box30328_29_gram281_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_29_gram327_run0 := by decide +kernel

private theorem box30328_29_gram327_run : box30328_29_gram281_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_29_gram327_run0 :=
  box30328_29_gram327_run0_eq

private def box30328_29_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram327_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram327_left : Option (Grid 12) := box30328_29_gram327_leftRows.map Grid.ofRows
private theorem box30328_29_gram327_left_eq : splitChild? row30328Orientation.signs box30328_29_gram327_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram327_left := by decide +kernel

private def box30328_29_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram327_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram327_right : Option (Grid 12) := box30328_29_gram327_rightRows.map Grid.ofRows
private theorem box30328_29_gram327_right_eq : splitChild? row30328Orientation.signs box30328_29_gram327_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram327_right := by decide +kernel

private def box30328_29_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram327_left.bind (run row30328Orientation.signs 10 0xa1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram328_run0 : Option (Grid 12) := box30328_29_gram328_run0Rows.map Grid.ofRows
private theorem box30328_29_gram328_run0_eq : (box30328_29_gram327_left.bind (run row30328Orientation.signs 10 0xa1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_29_gram328_run0 := by decide +kernel

private theorem box30328_29_gram328_run : box30328_29_gram327_left.bind (run row30328Orientation.signs 10 0xa1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_29_gram328_run0 :=
  box30328_29_gram328_run0_eq

private def box30328_29_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram328_run0 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram328_left : Option (Grid 12) := box30328_29_gram328_leftRows.map Grid.ofRows
private theorem box30328_29_gram328_left_eq : splitChild? row30328Orientation.signs box30328_29_gram328_run0 0 0 0 5 (153078703905422) false = box30328_29_gram328_left := by decide +kernel

private def box30328_29_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram328_run0 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram328_right : Option (Grid 12) := box30328_29_gram328_rightRows.map Grid.ofRows
private theorem box30328_29_gram328_right_eq : splitChild? row30328Orientation.signs box30328_29_gram328_run0 0 0 0 5 (153078703905422) true = box30328_29_gram328_right := by decide +kernel

private def box30328_29_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram328_left.bind (run row30328Orientation.signs 11 0x637272b571a532a0a370ba50a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_29_gram329_run0 : Option (Grid 12) := box30328_29_gram329_run0Rows.map Grid.ofRows
private theorem box30328_29_gram329_run0_eq : (box30328_29_gram328_left.bind (run row30328Orientation.signs 11 0x637272b571a532a0a370ba50a0b5b0a5b052a0512150)) = box30328_29_gram329_run0 := by decide +kernel

private theorem box30328_29_gram329_run : box30328_29_gram328_left.bind (run row30328Orientation.signs 11 0x637272b571a532a0a370ba50a0b5b0a5b052a0512150) = box30328_29_gram329_run0 :=
  box30328_29_gram329_run0_eq

private def box30328_29_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram329_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram329_left : Option (Grid 12) := box30328_29_gram329_leftRows.map Grid.ofRows
private theorem box30328_29_gram329_left_eq : splitChild? row30328Orientation.signs box30328_29_gram329_run0 0 0 0 7 (85577842500922) false = box30328_29_gram329_left := by decide +kernel

private def box30328_29_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram329_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram329_right : Option (Grid 12) := box30328_29_gram329_rightRows.map Grid.ofRows
private theorem box30328_29_gram329_right_eq : splitChild? row30328Orientation.signs box30328_29_gram329_run0 0 0 0 7 (85577842500922) true = box30328_29_gram329_right := by decide +kernel

private def box30328_29_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram329_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370))).map Grid.toRows)
private def box30328_29_gram330_run0 : Option (Grid 12) := box30328_29_gram330_run0Rows.map Grid.ofRows
private theorem box30328_29_gram330_run0_eq : (box30328_29_gram329_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370)) = box30328_29_gram330_run0 := by decide +kernel

private theorem box30328_29_gram330_run : box30328_29_gram329_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370) = box30328_29_gram330_run0 :=
  box30328_29_gram330_run0_eq

private def box30328_29_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram330_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram330_left : Option (Grid 12) := box30328_29_gram330_leftRows.map Grid.ofRows
private theorem box30328_29_gram330_left_eq : splitChild? row30328Orientation.signs box30328_29_gram330_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram330_left := by decide +kernel

private def box30328_29_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram330_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram330_right : Option (Grid 12) := box30328_29_gram330_rightRows.map Grid.ofRows
private theorem box30328_29_gram330_right_eq : splitChild? row30328Orientation.signs box30328_29_gram330_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram330_right := by decide +kernel

private def box30328_29_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram330_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram331_run0 : Option (Grid 12) := box30328_29_gram331_run0Rows.map Grid.ofRows
private theorem box30328_29_gram331_run0_eq : (box30328_29_gram330_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram331_run0 := by decide +kernel

private theorem box30328_29_gram331_run : box30328_29_gram330_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram331_run0 :=
  box30328_29_gram331_run0_eq

def box30328_29_gram331 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram331_checked : box30328_29_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram330_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram331_run (by decide +kernel)

private def box30328_29_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram330_right.bind (run row30328Orientation.signs 32 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a85387538653a253825363a2a372a6b065b086a063705310321043b853b7a672607274b171b082a072a0b3703170823031b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_29_gram332_run0 : Option (Grid 12) := box30328_29_gram332_run0Rows.map Grid.ofRows
private theorem box30328_29_gram332_run0_eq : (box30328_29_gram330_right.bind (run row30328Orientation.signs 32 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a85387538653a253825363a2a372a6b065b086a063705310321043b853b7a672607274b171b082a072a0b3703170823031b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_29_gram332_run0 := by decide +kernel

private def box30328_29_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram332_run0.bind (run row30328Orientation.signs 32 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a8538753))).map Grid.toRows)
private def box30328_29_gram332_run32 : Option (Grid 12) := box30328_29_gram332_run32Rows.map Grid.ofRows
private theorem box30328_29_gram332_run32_eq : (box30328_29_gram332_run0.bind (run row30328Orientation.signs 32 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a8538753)) = box30328_29_gram332_run32 := by decide +kernel

private def box30328_29_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram332_run32.bind (run row30328Orientation.signs 16 0x63213180321063b881b6217661949184807398728672917281528052647187b0))).map Grid.toRows)
private def box30328_29_gram332_run64 : Option (Grid 12) := box30328_29_gram332_run64Rows.map Grid.ofRows
private theorem box30328_29_gram332_run64_eq : (box30328_29_gram332_run32.bind (run row30328Orientation.signs 16 0x63213180321063b881b6217661949184807398728672917281528052647187b0)) = box30328_29_gram332_run64 := by decide +kernel

private theorem box30328_29_gram332_run : box30328_29_gram330_right.bind (run row30328Orientation.signs 80 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a85387538653a253825363a2a372a6b065b086a063705310321043b853b7a672607274b171b082a072a0b3703170823031b772b5a0b571a5b0a5ba758073a85387535370) = box30328_29_gram332_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a85387538653a253825363a2a372a6b065b086a063705310321043b853b7a672607274b171b082a072a0b3703170823031b772b5a0b571a5b0a5ba758073a85387535370 box30328_29_gram332_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a8538753 box30328_29_gram332_run32_eq (box30328_29_gram332_run64_eq))

def box30328_29_gram332 : Tree 12 := .close 80 0x63213180321063b881b6217661949184807398728672917281528052647187b072a074808730813064a982b692a67483807397a28672805287b0a6b0a480a870873082b692a68653a253a372617260728052653272a063b882b68073a85387538653a253825363a2a372a6b065b086a063705310321043b853b7a672607274b171b082a072a0b3703170823031b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_29_gram332_checked : box30328_29_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram330_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram332_run (by decide +kernel)

def box30328_29_gram330 : Tree 12 := .split 5 0x53b7b37071b0b3a0a370 5 7 (-199344004237883) box30328_29_gram331 box30328_29_gram332
private theorem box30328_29_gram330_checked : box30328_29_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram329_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram330_run box30328_29_gram330_left_eq box30328_29_gram330_right_eq box30328_29_gram331_checked box30328_29_gram332_checked

private def box30328_29_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram329_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram333_run0 : Option (Grid 12) := box30328_29_gram333_run0Rows.map Grid.ofRows
private theorem box30328_29_gram333_run0_eq : (box30328_29_gram329_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram333_run0 := by decide +kernel

private theorem box30328_29_gram333_run : box30328_29_gram329_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram333_run0 :=
  box30328_29_gram333_run0_eq

def box30328_29_gram333 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram333_checked : box30328_29_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram333_run (by decide +kernel)

def box30328_29_gram329 : Tree 12 := .split 11 0x637272b571a532a0a370ba50a0b5b0a5b052a0512150 0 7 (85577842500922) box30328_29_gram330 box30328_29_gram333
private theorem box30328_29_gram329_checked : box30328_29_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram329_run box30328_29_gram329_left_eq box30328_29_gram329_right_eq box30328_29_gram330_checked box30328_29_gram333_checked

private def box30328_29_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram328_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram334_run0 : Option (Grid 12) := box30328_29_gram334_run0Rows.map Grid.ofRows
private theorem box30328_29_gram334_run0_eq : (box30328_29_gram328_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram334_run0 := by decide +kernel

private theorem box30328_29_gram334_run : box30328_29_gram328_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram334_run0 :=
  box30328_29_gram334_run0_eq

def box30328_29_gram334 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram334_checked : box30328_29_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram328_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram334_run (by decide +kernel)

def box30328_29_gram328 : Tree 12 := .split 10 0xa1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (153078703905422) box30328_29_gram329 box30328_29_gram334
private theorem box30328_29_gram328_checked : box30328_29_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram327_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram328_run box30328_29_gram328_left_eq box30328_29_gram328_right_eq box30328_29_gram329_checked box30328_29_gram334_checked

private def box30328_29_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram327_right.bind (run row30328Orientation.signs 32 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram335_run0 : Option (Grid 12) := box30328_29_gram335_run0Rows.map Grid.ofRows
private theorem box30328_29_gram335_run0_eq : (box30328_29_gram327_right.bind (run row30328Orientation.signs 32 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_29_gram335_run0 := by decide +kernel

private def box30328_29_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram335_run0.bind (run row30328Orientation.signs 15 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b5))).map Grid.toRows)
private def box30328_29_gram335_run32 : Option (Grid 12) := box30328_29_gram335_run32Rows.map Grid.ofRows
private theorem box30328_29_gram335_run32_eq : (box30328_29_gram335_run0.bind (run row30328Orientation.signs 15 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b5)) = box30328_29_gram335_run32 := by decide +kernel

private theorem box30328_29_gram335_run : box30328_29_gram327_right.bind (run row30328Orientation.signs 47 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_29_gram335_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_29_gram335_run0_eq (box30328_29_gram335_run32_eq)

private def box30328_29_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram335_run32 0 0 0 5 (153078703905422) false).map Grid.toRows)
private def box30328_29_gram335_left : Option (Grid 12) := box30328_29_gram335_leftRows.map Grid.ofRows
private theorem box30328_29_gram335_left_eq : splitChild? row30328Orientation.signs box30328_29_gram335_run32 0 0 0 5 (153078703905422) false = box30328_29_gram335_left := by decide +kernel

private def box30328_29_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram335_run32 0 0 0 5 (153078703905422) true).map Grid.toRows)
private def box30328_29_gram335_right : Option (Grid 12) := box30328_29_gram335_rightRows.map Grid.ofRows
private theorem box30328_29_gram335_right_eq : splitChild? row30328Orientation.signs box30328_29_gram335_run32 0 0 0 5 (153078703905422) true = box30328_29_gram335_right := by decide +kernel

private def box30328_29_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram335_left.bind (run row30328Orientation.signs 17 0xa37232a0a37232a0a37271b072a032a0a3704210a0b5b0a56072b052a05172a02150))).map Grid.toRows)
private def box30328_29_gram336_run0 : Option (Grid 12) := box30328_29_gram336_run0Rows.map Grid.ofRows
private theorem box30328_29_gram336_run0_eq : (box30328_29_gram335_left.bind (run row30328Orientation.signs 17 0xa37232a0a37232a0a37271b072a032a0a3704210a0b5b0a56072b052a05172a02150)) = box30328_29_gram336_run0 := by decide +kernel

private theorem box30328_29_gram336_run : box30328_29_gram335_left.bind (run row30328Orientation.signs 17 0xa37232a0a37232a0a37271b072a032a0a3704210a0b5b0a56072b052a05172a02150) = box30328_29_gram336_run0 :=
  box30328_29_gram336_run0_eq

private def box30328_29_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram336_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram336_left : Option (Grid 12) := box30328_29_gram336_leftRows.map Grid.ofRows
private theorem box30328_29_gram336_left_eq : splitChild? row30328Orientation.signs box30328_29_gram336_run0 0 0 0 7 (85577842500922) false = box30328_29_gram336_left := by decide +kernel

private def box30328_29_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram336_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram336_right : Option (Grid 12) := box30328_29_gram336_rightRows.map Grid.ofRows
private theorem box30328_29_gram336_right_eq : splitChild? row30328Orientation.signs box30328_29_gram336_run0 0 0 0 7 (85577842500922) true = box30328_29_gram336_right := by decide +kernel

private def box30328_29_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram336_left.bind (run row30328Orientation.signs 32 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653a2538253a372637265b072a063b8867382738753a253a37263726072b07171b072a0637053103210a8b753b7b370317031b7a0726072b07171b0b3a072a0ba70))).map Grid.toRows)
private def box30328_29_gram337_run0 : Option (Grid 12) := box30328_29_gram337_run0Rows.map Grid.ofRows
private theorem box30328_29_gram337_run0_eq : (box30328_29_gram336_left.bind (run row30328Orientation.signs 32 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653a2538253a372637265b072a063b8867382738753a253a37263726072b07171b072a0637053103210a8b753b7b370317031b7a0726072b07171b0b3a072a0ba70)) = box30328_29_gram337_run0 := by decide +kernel

private def box30328_29_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram337_run0.bind (run row30328Orientation.signs 32 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653))).map Grid.toRows)
private def box30328_29_gram337_run32 : Option (Grid 12) := box30328_29_gram337_run32Rows.map Grid.ofRows
private theorem box30328_29_gram337_run32_eq : (box30328_29_gram337_run0.bind (run row30328Orientation.signs 32 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653)) = box30328_29_gram337_run32 := by decide +kernel

private def box30328_29_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram337_run32.bind (run row30328Orientation.signs 30 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052))).map Grid.toRows)
private def box30328_29_gram337_run64 : Option (Grid 12) := box30328_29_gram337_run64Rows.map Grid.ofRows
private theorem box30328_29_gram337_run64_eq : (box30328_29_gram337_run32.bind (run row30328Orientation.signs 30 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052)) = box30328_29_gram337_run64 := by decide +kernel

private theorem box30328_29_gram337_run : box30328_29_gram336_left.bind (run row30328Orientation.signs 94 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653a2538253a372637265b072a063b8867382738753a253a37263726072b07171b072a0637053103210a8b753b7b370317031b7a0726072b07171b0b3a072a0ba70) = box30328_29_gram337_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653a2538253a372637265b072a063b8867382738753a253a37263726072b07171b072a0637053103210a8b753b7b370317031b7a0726072b07171b0b3a072a0ba70 box30328_29_gram337_run0_eq (run_from_eq row30328Orientation.signs 32 30 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653 box30328_29_gram337_run32_eq (box30328_29_gram337_run64_eq))

def box30328_29_gram337 : Tree 12 := .close 94 0xb46064a9a4826052a832a6324081b4714271746164317480a85031508730813064a9658782b663858765748380738653a25382535382617281528052873285326532408187b0a6b072a0a480813063b843b881b7658782b687658073a853a253825353828672a372a072607287628052a8328732653263b882b68653a2538253a372637265b072a063b8867382738753a253a37263726072b07171b072a0637053103210a8b753b7b370317031b7a0726072b07171b0b3a072a0ba70
private theorem box30328_29_gram337_checked : box30328_29_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram337_run (by decide +kernel)

private def box30328_29_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram336_right.bind (run row30328Orientation.signs 1 0xb3a0))).map Grid.toRows)
private def box30328_29_gram338_run0 : Option (Grid 12) := box30328_29_gram338_run0Rows.map Grid.ofRows
private theorem box30328_29_gram338_run0_eq : (box30328_29_gram336_right.bind (run row30328Orientation.signs 1 0xb3a0)) = box30328_29_gram338_run0 := by decide +kernel

private theorem box30328_29_gram338_run : box30328_29_gram336_right.bind (run row30328Orientation.signs 1 0xb3a0) = box30328_29_gram338_run0 :=
  box30328_29_gram338_run0_eq

private def box30328_29_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram338_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram338_left : Option (Grid 12) := box30328_29_gram338_leftRows.map Grid.ofRows
private theorem box30328_29_gram338_left_eq : splitChild? row30328Orientation.signs box30328_29_gram338_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram338_left := by decide +kernel

private def box30328_29_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram338_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram338_right : Option (Grid 12) := box30328_29_gram338_rightRows.map Grid.ofRows
private theorem box30328_29_gram338_right_eq : splitChild? row30328Orientation.signs box30328_29_gram338_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram338_right := by decide +kernel

private def box30328_29_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram338_left.bind (run row30328Orientation.signs 32 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b68073867287628052873272a082b6865363b886738753a253825363a2637082305310321080738753a6b065b031703150a3b753b731b7607265a0b37072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram339_run0 : Option (Grid 12) := box30328_29_gram339_run0Rows.map Grid.ofRows
private theorem box30328_29_gram339_run0_eq : (box30328_29_gram338_left.bind (run row30328Orientation.signs 32 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b68073867287628052873272a082b6865363b886738753a253825363a2637082305310321080738753a6b065b031703150a3b753b731b7607265a0b37072b5a0b571a5b0a5ba75)) = box30328_29_gram339_run0 := by decide +kernel

private def box30328_29_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram339_run0.bind (run row30328Orientation.signs 23 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b6807386728762))).map Grid.toRows)
private def box30328_29_gram339_run32 : Option (Grid 12) := box30328_29_gram339_run32Rows.map Grid.ofRows
private theorem box30328_29_gram339_run32_eq : (box30328_29_gram339_run0.bind (run row30328Orientation.signs 23 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b6807386728762)) = box30328_29_gram339_run32 := by decide +kernel

private theorem box30328_29_gram339_run : box30328_29_gram338_left.bind (run row30328Orientation.signs 55 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b68073867287628052873272a082b6865363b886738753a253825363a2637082305310321080738753a6b065b031703150a3b753b731b7607265a0b37072b5a0b571a5b0a5ba75) = box30328_29_gram339_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b68073867287628052873272a082b6865363b886738753a253825363a2637082305310321080738753a6b065b031703150a3b753b731b7607265a0b37072b5a0b571a5b0a5ba75 box30328_29_gram339_run0_eq (box30328_29_gram339_run32_eq)

def box30328_29_gram339 : Tree 12 := .close 55 0x6073768260526370873065878276638587658253538286728052605285326532873063b8658782b68073867287628052873272a082b6865363b886738753a253825363a2637082305310321080738753a6b065b031703150a3b753b731b7607265a0b37072b5a0b571a5b0a5ba75
private theorem box30328_29_gram339_checked : box30328_29_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram338_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram339_run (by decide +kernel)

private def box30328_29_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram338_right.bind (run row30328Orientation.signs 32 0x852082767685807386538762805287328532653272a063b882b68653a25382536532321063b853b786738273875363a2a3726372a072b370317053103210b07171b0317031b7a2b572b5b1a571a5b0a5ba75b275a175))).map Grid.toRows)
private def box30328_29_gram340_run0 : Option (Grid 12) := box30328_29_gram340_run0Rows.map Grid.ofRows
private theorem box30328_29_gram340_run0_eq : (box30328_29_gram338_right.bind (run row30328Orientation.signs 32 0x852082767685807386538762805287328532653272a063b882b68653a25382536532321063b853b786738273875363a2a3726372a072b370317053103210b07171b0317031b7a2b572b5b1a571a5b0a5ba75b275a175)) = box30328_29_gram340_run0 := by decide +kernel

private def box30328_29_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram340_run0.bind (run row30328Orientation.signs 11 0x852082767685807386538762805287328532653272a0))).map Grid.toRows)
private def box30328_29_gram340_run32 : Option (Grid 12) := box30328_29_gram340_run32Rows.map Grid.ofRows
private theorem box30328_29_gram340_run32_eq : (box30328_29_gram340_run0.bind (run row30328Orientation.signs 11 0x852082767685807386538762805287328532653272a0)) = box30328_29_gram340_run32 := by decide +kernel

private theorem box30328_29_gram340_run : box30328_29_gram338_right.bind (run row30328Orientation.signs 43 0x852082767685807386538762805287328532653272a063b882b68653a25382536532321063b853b786738273875363a2a3726372a072b370317053103210b07171b0317031b7a2b572b5b1a571a5b0a5ba75b275a175) = box30328_29_gram340_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082767685807386538762805287328532653272a063b882b68653a25382536532321063b853b786738273875363a2a3726372a072b370317053103210b07171b0317031b7a2b572b5b1a571a5b0a5ba75b275a175 box30328_29_gram340_run0_eq (box30328_29_gram340_run32_eq)

def box30328_29_gram340 : Tree 12 := .close 43 0x852082767685807386538762805287328532653272a063b882b68653a25382536532321063b853b786738273875363a2a3726372a072b370317053103210b07171b0317031b7a2b572b5b1a571a5b0a5ba75b275a175
private theorem box30328_29_gram340_checked : box30328_29_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram338_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram340_run (by decide +kernel)

def box30328_29_gram338 : Tree 12 := .split 1 0xb3a0 5 7 (-179373169228637) box30328_29_gram339 box30328_29_gram340
private theorem box30328_29_gram338_checked : box30328_29_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram336_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram338_run box30328_29_gram338_left_eq box30328_29_gram338_right_eq box30328_29_gram339_checked box30328_29_gram340_checked

def box30328_29_gram336 : Tree 12 := .split 17 0xa37232a0a37232a0a37271b072a032a0a3704210a0b5b0a56072b052a05172a02150 0 7 (85577842500922) box30328_29_gram337 box30328_29_gram338
private theorem box30328_29_gram336_checked : box30328_29_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram335_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram336_run box30328_29_gram336_left_eq box30328_29_gram336_right_eq box30328_29_gram337_checked box30328_29_gram338_checked

private def box30328_29_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram335_right.bind (run row30328Orientation.signs 11 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_29_gram341_run0 : Option (Grid 12) := box30328_29_gram341_run0Rows.map Grid.ofRows
private theorem box30328_29_gram341_run0_eq : (box30328_29_gram335_right.bind (run row30328Orientation.signs 11 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a52150)) = box30328_29_gram341_run0 := by decide +kernel

private theorem box30328_29_gram341_run : box30328_29_gram335_right.bind (run row30328Orientation.signs 11 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a52150) = box30328_29_gram341_run0 :=
  box30328_29_gram341_run0_eq

private def box30328_29_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram341_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram341_left : Option (Grid 12) := box30328_29_gram341_leftRows.map Grid.ofRows
private theorem box30328_29_gram341_left_eq : splitChild? row30328Orientation.signs box30328_29_gram341_run0 0 0 0 7 (85577842500922) false = box30328_29_gram341_left := by decide +kernel

private def box30328_29_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram341_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram341_right : Option (Grid 12) := box30328_29_gram341_rightRows.map Grid.ofRows
private theorem box30328_29_gram341_right_eq : splitChild? row30328Orientation.signs box30328_29_gram341_run0 0 0 0 7 (85577842500922) true = box30328_29_gram341_right := by decide +kernel

private def box30328_29_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram341_left.bind (run row30328Orientation.signs 32 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b882b686538253653263b853b786738273875365a0b370b310531032103170312071b063703270b052b271b07165b071b072a0a0726072b052b271b07171b072a0))).map Grid.toRows)
private def box30328_29_gram342_run0 : Option (Grid 12) := box30328_29_gram342_run0Rows.map Grid.ofRows
private theorem box30328_29_gram342_run0_eq : (box30328_29_gram341_left.bind (run row30328Orientation.signs 32 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b882b686538253653263b853b786738273875365a0b370b310531032103170312071b063703270b052b271b07165b071b072a0a0726072b052b271b07171b072a0)) = box30328_29_gram342_run0 := by decide +kernel

private def box30328_29_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram342_run0.bind (run row30328Orientation.signs 27 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b8))).map Grid.toRows)
private def box30328_29_gram342_run32 : Option (Grid 12) := box30328_29_gram342_run32Rows.map Grid.ofRows
private theorem box30328_29_gram342_run32_eq : (box30328_29_gram342_run0.bind (run row30328Orientation.signs 27 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b8)) = box30328_29_gram342_run32 := by decide +kernel

private theorem box30328_29_gram342_run : box30328_29_gram341_left.bind (run row30328Orientation.signs 59 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b882b686538253653263b853b786738273875365a0b370b310531032103170312071b063703270b052b271b07165b071b072a0a0726072b052b271b07171b072a0) = box30328_29_gram342_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b882b686538253653263b853b786738273875365a0b370b310531032103170312071b063703270b052b271b07165b071b072a0a0726072b052b271b07171b072a0 box30328_29_gram342_run0_eq (box30328_29_gram342_run32_eq)

def box30328_29_gram342 : Tree 12 := .close 59 0x6073605276306587638587655382605285326532873065878276638553828672805285326532873063b882b6807386538052653263b882b686538253653263b853b786738273875365a0b370b310531032103170312071b063703270b052b271b07165b071b072a0a0726072b052b271b07171b072a0
private theorem box30328_29_gram342_checked : box30328_29_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram341_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram342_run (by decide +kernel)

private theorem box30328_29_gram343_run : box30328_29_gram341_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram341_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram341_right

private def box30328_29_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram341_right 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram343_left : Option (Grid 12) := box30328_29_gram343_leftRows.map Grid.ofRows
private theorem box30328_29_gram343_left_eq : splitChild? row30328Orientation.signs box30328_29_gram341_right 0 0 5 7 (-179373169228637) false = box30328_29_gram343_left := by decide +kernel

private def box30328_29_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram341_right 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram343_right : Option (Grid 12) := box30328_29_gram343_rightRows.map Grid.ofRows
private theorem box30328_29_gram343_right_eq : splitChild? row30328Orientation.signs box30328_29_gram341_right 0 0 5 7 (-179373169228637) true = box30328_29_gram343_right := by decide +kernel

private def box30328_29_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram343_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram344_run0 : Option (Grid 12) := box30328_29_gram344_run0Rows.map Grid.ofRows
private theorem box30328_29_gram344_run0_eq : (box30328_29_gram343_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram344_run0 := by decide +kernel

private theorem box30328_29_gram344_run : box30328_29_gram343_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram344_run0 :=
  box30328_29_gram344_run0_eq

def box30328_29_gram344 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram344_checked : box30328_29_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram343_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram344_run (by decide +kernel)

private def box30328_29_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram343_right.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5b0a58673a85363a2a051a6b0a1b071b0b3706370317031726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b5b1a571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_29_gram345_run0 : Option (Grid 12) := box30328_29_gram345_run0Rows.map Grid.ofRows
private theorem box30328_29_gram345_run0_eq : (box30328_29_gram343_right.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5b0a58673a85363a2a051a6b0a1b071b0b3706370317031726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b5b1a571a5b0a5ba75807387535370)) = box30328_29_gram345_run0 := by decide +kernel

private def box30328_29_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram345_run0.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_29_gram345_run32 : Option (Grid 12) := box30328_29_gram345_run32Rows.map Grid.ofRows
private theorem box30328_29_gram345_run32_eq : (box30328_29_gram345_run0.bind (run row30328Orientation.signs 32 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5)) = box30328_29_gram345_run32 := by decide +kernel

private def box30328_29_gram345_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram345_run32.bind (run row30328Orientation.signs 30 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b680736073865382536572))).map Grid.toRows)
private def box30328_29_gram345_run64 : Option (Grid 12) := box30328_29_gram345_run64Rows.map Grid.ofRows
private theorem box30328_29_gram345_run64_eq : (box30328_29_gram345_run32.bind (run row30328Orientation.signs 30 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b680736073865382536572)) = box30328_29_gram345_run64 := by decide +kernel

private theorem box30328_29_gram345_run : box30328_29_gram343_right.bind (run row30328Orientation.signs 94 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5b0a58673a85363a2a051a6b0a1b071b0b3706370317031726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b5b1a571a5b0a5ba75807387535370) = box30328_29_gram345_run64 :=
  run_from_eq row30328Orientation.signs 32 62 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5b0a58673a85363a2a051a6b0a1b071b0b3706370317031726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b5b1a571a5b0a5ba75807387535370 box30328_29_gram345_run0_eq (run_from_eq row30328Orientation.signs 32 30 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5 box30328_29_gram345_run32_eq (box30328_29_gram345_run64_eq))

def box30328_29_gram345 : Tree 12 := .close 94 0x832032108276327631a5768563857285658380737263865382535382a3728762805285326532a1b063708730321063b882b68073607386538253657287628052653272a063703170321063b853b782b6a2b5a0b5b3a58673875382536072b05271b0b2a082a072a0b37031705310321063b853b782b6a2b5a0b5b1a5b0a58673a85363a2a051a6b0a1b071b0b3706370317031726072b052a051a1b071b0b3a0b2a072a032a0a370a8b772b5a0b5b1a571a5b0a5ba75807387535370
private theorem box30328_29_gram345_checked : box30328_29_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram343_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram345_run (by decide +kernel)

def box30328_29_gram343 : Tree 12 := .split 0 0x0 5 7 (-179373169228637) box30328_29_gram344 box30328_29_gram345
private theorem box30328_29_gram343_checked : box30328_29_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram341_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram343_run box30328_29_gram343_left_eq box30328_29_gram343_right_eq box30328_29_gram344_checked box30328_29_gram345_checked

def box30328_29_gram341 : Tree 12 := .split 11 0xa051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b0a52150 0 7 (85577842500922) box30328_29_gram342 box30328_29_gram343
private theorem box30328_29_gram341_checked : box30328_29_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram341_run box30328_29_gram341_left_eq box30328_29_gram341_right_eq box30328_29_gram342_checked box30328_29_gram343_checked

def box30328_29_gram335 : Tree 12 := .split 47 0x72b571a56372a1b0b2a03270a0b5b0a5b05274b1a051a1b0b2a072b5a0b571a5b0a5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (153078703905422) box30328_29_gram336 box30328_29_gram341
private theorem box30328_29_gram335_checked : box30328_29_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram327_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram335_run box30328_29_gram335_left_eq box30328_29_gram335_right_eq box30328_29_gram336_checked box30328_29_gram341_checked

def box30328_29_gram327 : Tree 12 := .split 1 0x4051 5 7 (-189358586733260) box30328_29_gram328 box30328_29_gram335
theorem box30328_29_gram327_checked : box30328_29_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram281_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram327_run box30328_29_gram327_left_eq box30328_29_gram327_right_eq box30328_29_gram328_checked box30328_29_gram335_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
