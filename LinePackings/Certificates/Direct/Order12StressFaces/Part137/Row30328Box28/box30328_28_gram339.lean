module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram339_run : box30328_28_gram338_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram338_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram338_left

private def box30328_28_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_left 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram339_left : Option (Grid 12) := box30328_28_gram339_leftRows.map Grid.ofRows
private theorem box30328_28_gram339_left_eq : splitChild? row30328Orientation.signs box30328_28_gram338_left 0 0 5 7 (-189036698875532) false = box30328_28_gram339_left := by decide +kernel

private def box30328_28_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram338_left 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram339_right : Option (Grid 12) := box30328_28_gram339_rightRows.map Grid.ofRows
private theorem box30328_28_gram339_right_eq : splitChild? row30328Orientation.signs box30328_28_gram338_left 0 0 5 7 (-189036698875532) true = box30328_28_gram339_right := by decide +kernel

private def box30328_28_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram339_left.bind (run row30328Orientation.signs 12 0xa1b0b2a0a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram340_run0 : Option (Grid 12) := box30328_28_gram340_run0Rows.map Grid.ofRows
private theorem box30328_28_gram340_run0_eq : (box30328_28_gram339_left.bind (run row30328Orientation.signs 12 0xa1b0b2a0a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_28_gram340_run0 := by decide +kernel

private theorem box30328_28_gram340_run : box30328_28_gram339_left.bind (run row30328Orientation.signs 12 0xa1b0b2a0a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75) = box30328_28_gram340_run0 :=
  box30328_28_gram340_run0_eq

private def box30328_28_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram340_run0 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram340_left : Option (Grid 12) := box30328_28_gram340_leftRows.map Grid.ofRows
private theorem box30328_28_gram340_left_eq : splitChild? row30328Orientation.signs box30328_28_gram340_run0 0 0 0 5 (152780222060810) false = box30328_28_gram340_left := by decide +kernel

private def box30328_28_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram340_run0 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram340_right : Option (Grid 12) := box30328_28_gram340_rightRows.map Grid.ofRows
private theorem box30328_28_gram340_right_eq : splitChild? row30328Orientation.signs box30328_28_gram340_run0 0 0 0 5 (152780222060810) true = box30328_28_gram340_right := by decide +kernel

private def box30328_28_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram340_left.bind (run row30328Orientation.signs 8 0x637232a0a370a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_28_gram341_run0 : Option (Grid 12) := box30328_28_gram341_run0Rows.map Grid.ofRows
private theorem box30328_28_gram341_run0_eq : (box30328_28_gram340_left.bind (run row30328Orientation.signs 8 0x637232a0a370a0b5b0a5b052a0512150)) = box30328_28_gram341_run0 := by decide +kernel

private theorem box30328_28_gram341_run : box30328_28_gram340_left.bind (run row30328Orientation.signs 8 0x637232a0a370a0b5b0a5b052a0512150) = box30328_28_gram341_run0 :=
  box30328_28_gram341_run0_eq

private def box30328_28_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram341_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram341_left : Option (Grid 12) := box30328_28_gram341_leftRows.map Grid.ofRows
private theorem box30328_28_gram341_left_eq : splitChild? row30328Orientation.signs box30328_28_gram341_run0 0 0 0 7 (85142843986937) false = box30328_28_gram341_left := by decide +kernel

private def box30328_28_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram341_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram341_right : Option (Grid 12) := box30328_28_gram341_rightRows.map Grid.ofRows
private theorem box30328_28_gram341_right_eq : splitChild? row30328Orientation.signs box30328_28_gram341_run0 0 0 0 7 (85142843986937) true = box30328_28_gram341_right := by decide +kernel

private def box30328_28_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram341_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370))).map Grid.toRows)
private def box30328_28_gram342_run0 : Option (Grid 12) := box30328_28_gram342_run0Rows.map Grid.ofRows
private theorem box30328_28_gram342_run0_eq : (box30328_28_gram341_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370)) = box30328_28_gram342_run0 := by decide +kernel

private theorem box30328_28_gram342_run : box30328_28_gram341_left.bind (run row30328Orientation.signs 5 0x53b7b37071b0b3a0a370) = box30328_28_gram342_run0 :=
  box30328_28_gram342_run0_eq

private def box30328_28_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram342_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram342_left : Option (Grid 12) := box30328_28_gram342_leftRows.map Grid.ofRows
private theorem box30328_28_gram342_left_eq : splitChild? row30328Orientation.signs box30328_28_gram342_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram342_left := by decide +kernel

private def box30328_28_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram342_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram342_right : Option (Grid 12) := box30328_28_gram342_rightRows.map Grid.ofRows
private theorem box30328_28_gram342_right_eq : splitChild? row30328Orientation.signs box30328_28_gram342_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram342_right := by decide +kernel

private def box30328_28_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram342_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram343_run0 : Option (Grid 12) := box30328_28_gram343_run0Rows.map Grid.ofRows
private theorem box30328_28_gram343_run0_eq : (box30328_28_gram342_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram343_run0 := by decide +kernel

private theorem box30328_28_gram343_run : box30328_28_gram342_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram343_run0 :=
  box30328_28_gram343_run0_eq

def box30328_28_gram343 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram343_checked : box30328_28_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram342_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram343_run (by decide +kernel)

private def box30328_28_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram342_right.bind (run row30328Orientation.signs 32 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073a85387538653a25363a2a372a6b065b0637031505310321086ba43b853b7a853a672607274b1a1b071b072a0b370a370317031b772b5a0b571a5b0a5ba755370))).map Grid.toRows)
private def box30328_28_gram344_run0 : Option (Grid 12) := box30328_28_gram344_run0Rows.map Grid.ofRows
private theorem box30328_28_gram344_run0_eq : (box30328_28_gram342_right.bind (run row30328Orientation.signs 32 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073a85387538653a25363a2a372a6b065b0637031505310321086ba43b853b7a853a672607274b1a1b071b072a0b370a370317031b772b5a0b571a5b0a5ba755370)) = box30328_28_gram344_run0 := by decide +kernel

private def box30328_28_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram344_run0.bind (run row30328Orientation.signs 32 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073))).map Grid.toRows)
private def box30328_28_gram344_run32 : Option (Grid 12) := box30328_28_gram344_run32Rows.map Grid.ofRows
private theorem box30328_28_gram344_run32_eq : (box30328_28_gram344_run0.bind (run row30328Orientation.signs 32 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073)) = box30328_28_gram344_run32 := by decide +kernel

private def box30328_28_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram344_run32.bind (run row30328Orientation.signs 29 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b691847483))).map Grid.toRows)
private def box30328_28_gram344_run64 : Option (Grid 12) := box30328_28_gram344_run64Rows.map Grid.ofRows
private theorem box30328_28_gram344_run64_eq : (box30328_28_gram344_run32.bind (run row30328Orientation.signs 29 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b691847483)) = box30328_28_gram344_run64 := by decide +kernel

private theorem box30328_28_gram344_run : box30328_28_gram342_right.bind (run row30328Orientation.signs 93 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073a85387538653a25363a2a372a6b065b0637031505310321086ba43b853b7a853a672607274b1a1b071b072a0b370a370317031b772b5a0b571a5b0a5ba755370) = box30328_28_gram344_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073a85387538653a25363a2a372a6b065b0637031505310321086ba43b853b7a853a672607274b1a1b071b072a0b370a370317031b772b5a0b571a5b0a5ba755370 box30328_28_gram344_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073 box30328_28_gram344_run32_eq (box30328_28_gram344_run64_eq))

def box30328_28_gram344 : Tree 12 := .close 93 0x439293829872937293624362984242b1b471927142719761b46174614361b261726142619841643174808730813064a961a963b882b69184748397a29872a67286729172617281528052873297a072a0a480813082b692a68653a253825390a2a6726572a3728052a8326532b2a072a063b882b692a682738073a85387538653a25363a2a372a6b065b0637031505310321086ba43b853b7a853a672607274b1a1b071b072a0b370a370317031b772b5a0b571a5b0a5ba755370
private theorem box30328_28_gram344_checked : box30328_28_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram342_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram344_run (by decide +kernel)

def box30328_28_gram342 : Tree 12 := .split 5 0x53b7b37071b0b3a0a370 5 7 (-199090701332286) box30328_28_gram343 box30328_28_gram344
private theorem box30328_28_gram342_checked : box30328_28_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram341_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram342_run box30328_28_gram342_left_eq box30328_28_gram342_right_eq box30328_28_gram343_checked box30328_28_gram344_checked

private def box30328_28_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram341_right.bind (run row30328Orientation.signs 32 0x8073805285708750873082b6867280528750873082b68653825380526532321063b882b68653825386a0657063703170823031a58073a8538753a67263726072b3a0a3705370327072507150))).map Grid.toRows)
private def box30328_28_gram345_run0 : Option (Grid 12) := box30328_28_gram345_run0Rows.map Grid.ofRows
private theorem box30328_28_gram345_run0_eq : (box30328_28_gram341_right.bind (run row30328Orientation.signs 32 0x8073805285708750873082b6867280528750873082b68653825380526532321063b882b68653825386a0657063703170823031a58073a8538753a67263726072b3a0a3705370327072507150)) = box30328_28_gram345_run0 := by decide +kernel

private def box30328_28_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram345_run0.bind (run row30328Orientation.signs 6 0x8073805285708750873082b6))).map Grid.toRows)
private def box30328_28_gram345_run32 : Option (Grid 12) := box30328_28_gram345_run32Rows.map Grid.ofRows
private theorem box30328_28_gram345_run32_eq : (box30328_28_gram345_run0.bind (run row30328Orientation.signs 6 0x8073805285708750873082b6)) = box30328_28_gram345_run32 := by decide +kernel

private theorem box30328_28_gram345_run : box30328_28_gram341_right.bind (run row30328Orientation.signs 38 0x8073805285708750873082b6867280528750873082b68653825380526532321063b882b68653825386a0657063703170823031a58073a8538753a67263726072b3a0a3705370327072507150) = box30328_28_gram345_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x8073805285708750873082b6867280528750873082b68653825380526532321063b882b68653825386a0657063703170823031a58073a8538753a67263726072b3a0a3705370327072507150 box30328_28_gram345_run0_eq (box30328_28_gram345_run32_eq)

def box30328_28_gram345 : Tree 12 := .close 38 0x8073805285708750873082b6867280528750873082b68653825380526532321063b882b68653825386a0657063703170823031a58073a8538753a67263726072b3a0a3705370327072507150
private theorem box30328_28_gram345_checked : box30328_28_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram341_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram345_run (by decide +kernel)

def box30328_28_gram341 : Tree 12 := .split 8 0x637232a0a370a0b5b0a5b052a0512150 0 7 (85142843986937) box30328_28_gram342 box30328_28_gram345
private theorem box30328_28_gram341_checked : box30328_28_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram340_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram341_run box30328_28_gram341_left_eq box30328_28_gram341_right_eq box30328_28_gram342_checked box30328_28_gram345_checked

private def box30328_28_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram340_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram346_run0 : Option (Grid 12) := box30328_28_gram346_run0Rows.map Grid.ofRows
private theorem box30328_28_gram346_run0_eq : (box30328_28_gram340_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram346_run0 := by decide +kernel

private theorem box30328_28_gram346_run : box30328_28_gram340_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram346_run0 :=
  box30328_28_gram346_run0_eq

def box30328_28_gram346 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram346_checked : box30328_28_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram346_run (by decide +kernel)

def box30328_28_gram340 : Tree 12 := .split 12 0xa1b0b2a0a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75 0 5 (152780222060810) box30328_28_gram341 box30328_28_gram346
private theorem box30328_28_gram340_checked : box30328_28_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram339_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram340_run box30328_28_gram340_left_eq box30328_28_gram340_right_eq box30328_28_gram341_checked box30328_28_gram346_checked

private def box30328_28_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram339_right.bind (run row30328Orientation.signs 32 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram347_run0 : Option (Grid 12) := box30328_28_gram347_run0Rows.map Grid.ofRows
private theorem box30328_28_gram347_run0_eq : (box30328_28_gram339_right.bind (run row30328Orientation.signs 32 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_28_gram347_run0 := by decide +kernel

private def box30328_28_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram347_run0.bind (run row30328Orientation.signs 13 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_28_gram347_run32 : Option (Grid 12) := box30328_28_gram347_run32Rows.map Grid.ofRows
private theorem box30328_28_gram347_run32_eq : (box30328_28_gram347_run0.bind (run row30328Orientation.signs 13 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0)) = box30328_28_gram347_run32 := by decide +kernel

private theorem box30328_28_gram347_run : box30328_28_gram339_right.bind (run row30328Orientation.signs 45 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_28_gram347_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_28_gram347_run0_eq (box30328_28_gram347_run32_eq)

private def box30328_28_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram347_run32 0 0 0 5 (152780222060810) false).map Grid.toRows)
private def box30328_28_gram347_left : Option (Grid 12) := box30328_28_gram347_leftRows.map Grid.ofRows
private theorem box30328_28_gram347_left_eq : splitChild? row30328Orientation.signs box30328_28_gram347_run32 0 0 0 5 (152780222060810) false = box30328_28_gram347_left := by decide +kernel

private def box30328_28_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram347_run32 0 0 0 5 (152780222060810) true).map Grid.toRows)
private def box30328_28_gram347_right : Option (Grid 12) := box30328_28_gram347_rightRows.map Grid.ofRows
private theorem box30328_28_gram347_right_eq : splitChild? row30328Orientation.signs box30328_28_gram347_run32 0 0 0 5 (152780222060810) true = box30328_28_gram347_right := by decide +kernel

private def box30328_28_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram347_left.bind (run row30328Orientation.signs 22 0xb3a0a37232a0a37232a0a37232a0a37232a071b072a0a372a072b07171b072a032a0a3704210b052a0512150))).map Grid.toRows)
private def box30328_28_gram348_run0 : Option (Grid 12) := box30328_28_gram348_run0Rows.map Grid.ofRows
private theorem box30328_28_gram348_run0_eq : (box30328_28_gram347_left.bind (run row30328Orientation.signs 22 0xb3a0a37232a0a37232a0a37232a0a37232a071b072a0a372a072b07171b072a032a0a3704210b052a0512150)) = box30328_28_gram348_run0 := by decide +kernel

private theorem box30328_28_gram348_run : box30328_28_gram347_left.bind (run row30328Orientation.signs 22 0xb3a0a37232a0a37232a0a37232a0a37232a071b072a0a372a072b07171b072a032a0a3704210b052a0512150) = box30328_28_gram348_run0 :=
  box30328_28_gram348_run0_eq

private def box30328_28_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram348_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram348_left : Option (Grid 12) := box30328_28_gram348_leftRows.map Grid.ofRows
private theorem box30328_28_gram348_left_eq : splitChild? row30328Orientation.signs box30328_28_gram348_run0 0 0 0 7 (85142843986937) false = box30328_28_gram348_left := by decide +kernel

private def box30328_28_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram348_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram348_right : Option (Grid 12) := box30328_28_gram348_rightRows.map Grid.ofRows
private theorem box30328_28_gram348_right_eq : splitChild? row30328Orientation.signs box30328_28_gram348_run0 0 0 0 7 (85142843986937) true = box30328_28_gram348_right := by decide +kernel

private def box30328_28_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram348_left.bind (run row30328Orientation.signs 32 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b072a0531063b831b7867382738753a253a3726372a0726072b07165b071b072a0b370637053103210a8b731703172a072607274b1b07171b072a0ba70a270b170))).map Grid.toRows)
private def box30328_28_gram349_run0 : Option (Grid 12) := box30328_28_gram349_run0Rows.map Grid.ofRows
private theorem box30328_28_gram349_run0_eq : (box30328_28_gram348_left.bind (run row30328Orientation.signs 32 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b072a0531063b831b7867382738753a253a3726372a0726072b07165b071b072a0b370637053103210a8b731703172a072607274b1b07171b072a0ba70a270b170)) = box30328_28_gram349_run0 := by decide +kernel

private def box30328_28_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram349_run0.bind (run row30328Orientation.signs 32 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b0))).map Grid.toRows)
private def box30328_28_gram349_run32 : Option (Grid 12) := box30328_28_gram349_run32Rows.map Grid.ofRows
private theorem box30328_28_gram349_run32_eq : (box30328_28_gram349_run0.bind (run row30328Orientation.signs 32 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b0)) = box30328_28_gram349_run32 := by decide +kernel

private def box30328_28_gram349_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram349_run32.bind (run row30328Orientation.signs 31 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a0748087308130))).map Grid.toRows)
private def box30328_28_gram349_run64 : Option (Grid 12) := box30328_28_gram349_run64Rows.map Grid.ofRows
private theorem box30328_28_gram349_run64_eq : (box30328_28_gram349_run32.bind (run row30328Orientation.signs 31 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a0748087308130)) = box30328_28_gram349_run64 := by decide +kernel

private theorem box30328_28_gram349_run : box30328_28_gram348_left.bind (run row30328Orientation.signs 95 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b072a0531063b831b7867382738753a253a3726372a0726072b07165b071b072a0b370637053103210a8b731703172a072607274b1b07171b072a0ba70a270b170) = box30328_28_gram349_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b072a0531063b831b7867382738753a253a3726372a0726072b07165b071b072a0b370637053103210a8b731703172a072607274b1b07171b072a0ba70a270b170 box30328_28_gram349_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b0 box30328_28_gram349_run32_eq (box30328_28_gram349_run64_eq))

def box30328_28_gram349 : Tree 12 := .close 95 0x64316321316064a961a9638591848653a482538243829872a17291726172876281526052a8328732853265324271a6b076b071b097a072a074808730813063b8658782b6876574838073a853a253825390a253828672a372a07260728762805260528732653263b843b882b692a68653a2538253a672a3726372a6b076b072a0531063b831b7867382738753a253a3726372a0726072b07165b071b072a0b370637053103210a8b731703172a072607274b1b07171b072a0ba70a270b170
private theorem box30328_28_gram349_checked : box30328_28_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram348_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram349_run (by decide +kernel)

private def box30328_28_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram348_right.bind (run row30328Orientation.signs 23 0x72a0637063b882b686a0a8538253a672a372a0726072a8b7827380738753a253a37253103210317053b731b7b370))).map Grid.toRows)
private def box30328_28_gram350_run0 : Option (Grid 12) := box30328_28_gram350_run0Rows.map Grid.ofRows
private theorem box30328_28_gram350_run0_eq : (box30328_28_gram348_right.bind (run row30328Orientation.signs 23 0x72a0637063b882b686a0a8538253a672a372a0726072a8b7827380738753a253a37253103210317053b731b7b370)) = box30328_28_gram350_run0 := by decide +kernel

private theorem box30328_28_gram350_run : box30328_28_gram348_right.bind (run row30328Orientation.signs 23 0x72a0637063b882b686a0a8538253a672a372a0726072a8b7827380738753a253a37253103210317053b731b7b370) = box30328_28_gram350_run0 :=
  box30328_28_gram350_run0_eq

private def box30328_28_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram350_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram350_left : Option (Grid 12) := box30328_28_gram350_leftRows.map Grid.ofRows
private theorem box30328_28_gram350_left_eq : splitChild? row30328Orientation.signs box30328_28_gram350_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram350_left := by decide +kernel

private def box30328_28_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram350_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram350_right : Option (Grid 12) := box30328_28_gram350_rightRows.map Grid.ofRows
private theorem box30328_28_gram350_right_eq : splitChild? row30328Orientation.signs box30328_28_gram350_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram350_right := by decide +kernel

private def box30328_28_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram350_left.bind (run row30328Orientation.signs 32 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a37263728052873265325310321063b843b853b782b68653a253637261726072653274b172a0b37031703150b41063b853b772b5a0b571a5b0a5ba75867387536572))).map Grid.toRows)
private def box30328_28_gram351_run0 : Option (Grid 12) := box30328_28_gram351_run0Rows.map Grid.ofRows
private theorem box30328_28_gram351_run0_eq : (box30328_28_gram350_left.bind (run row30328Orientation.signs 32 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a37263728052873265325310321063b843b853b782b68653a253637261726072653274b172a0b37031703150b41063b853b772b5a0b571a5b0a5ba75867387536572)) = box30328_28_gram351_run0 := by decide +kernel

private def box30328_28_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram351_run0.bind (run row30328Orientation.signs 32 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a372))).map Grid.toRows)
private def box30328_28_gram351_run32 : Option (Grid 12) := box30328_28_gram351_run32Rows.map Grid.ofRows
private theorem box30328_28_gram351_run32_eq : (box30328_28_gram351_run0.bind (run row30328Orientation.signs 32 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a372)) = box30328_28_gram351_run32 := by decide +kernel

private def box30328_28_gram351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram351_run32.bind (run row30328Orientation.signs 11 0xa643a672a372a432643242717461436161b031503210))).map Grid.toRows)
private def box30328_28_gram351_run64 : Option (Grid 12) := box30328_28_gram351_run64Rows.map Grid.ofRows
private theorem box30328_28_gram351_run64_eq : (box30328_28_gram351_run32.bind (run row30328Orientation.signs 11 0xa643a672a372a432643242717461436161b031503210)) = box30328_28_gram351_run64 := by decide +kernel

private theorem box30328_28_gram351_run : box30328_28_gram350_left.bind (run row30328Orientation.signs 75 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a37263728052873265325310321063b843b853b782b68653a253637261726072653274b172a0b37031703150b41063b853b772b5a0b571a5b0a5ba75867387536572) = box30328_28_gram351_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a37263728052873265325310321063b843b853b782b68653a253637261726072653274b172a0b37031703150b41063b853b772b5a0b571a5b0a5ba75867387536572 box30328_28_gram351_run0_eq (run_from_eq row30328Orientation.signs 32 11 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a372 box30328_28_gram351_run32_eq (box30328_28_gram351_run64_eq))

def box30328_28_gram351 : Tree 12 := .close 75 0xa643a672a372a432643242717461436161b03150321064a9728631a5638560738653a2538253a48253824382a832853265324271a6b0a1b071b07480873063b8658782b6876574838073a85387538653a2538253a37263728052873265325310321063b843b853b782b68653a253637261726072653274b172a0b37031703150b41063b853b772b5a0b571a5b0a5ba75867387536572
private theorem box30328_28_gram351_checked : box30328_28_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram350_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram351_run (by decide +kernel)

private def box30328_28_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram350_right.bind (run row30328Orientation.signs 32 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a0728732653271b072a0b370b3105310321063b853b731b782b6a2b5b1a5b275a17586736372a0728762b07171b072a0b3703170a0b7b0a7a2b572b5b1a571a5ba75b275a175))).map Grid.toRows)
private def box30328_28_gram352_run0 : Option (Grid 12) := box30328_28_gram352_run0Rows.map Grid.ofRows
private theorem box30328_28_gram352_run0_eq : (box30328_28_gram350_right.bind (run row30328Orientation.signs 32 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a0728732653271b072a0b370b3105310321063b853b731b782b6a2b5b1a5b275a17586736372a0728762b07171b072a0b3703170a0b7b0a7a2b572b5b1a571a5ba75b275a175)) = box30328_28_gram352_run0 := by decide +kernel

private def box30328_28_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram352_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a07287326532))).map Grid.toRows)
private def box30328_28_gram352_run32 : Option (Grid 12) := box30328_28_gram352_run32Rows.map Grid.ofRows
private theorem box30328_28_gram352_run32_eq : (box30328_28_gram352_run0.bind (run row30328Orientation.signs 32 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a07287326532)) = box30328_28_gram352_run32 := by decide +kernel

private def box30328_28_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram352_run32.bind (run row30328Orientation.signs 3 0x807676856085))).map Grid.toRows)
private def box30328_28_gram352_run64 : Option (Grid 12) := box30328_28_gram352_run64Rows.map Grid.ofRows
private theorem box30328_28_gram352_run64_eq : (box30328_28_gram352_run32.bind (run row30328Orientation.signs 3 0x807676856085)) = box30328_28_gram352_run64 := by decide +kernel

private theorem box30328_28_gram352_run : box30328_28_gram350_right.bind (run row30328Orientation.signs 67 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a0728732653271b072a0b370b3105310321063b853b731b782b6a2b5b1a5b275a17586736372a0728762b07171b072a0b3703170a0b7b0a7a2b572b5b1a571a5ba75b275a175) = box30328_28_gram352_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a0728732653271b072a0b370b3105310321063b853b731b782b6a2b5b1a5b275a17586736372a0728762b07171b072a0b3703170a0b7b0a7a2b572b5b1a571a5ba75b275a175 box30328_28_gram352_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a07287326532 box30328_28_gram352_run32_eq (box30328_28_gram352_run64_eq))

def box30328_28_gram352 : Tree 12 := .close 67 0x8076768560858765658370838073865353826372876280526052873276328532653272a0321063b831b765878276b1a5a17587658653a25382536572a3726372a0728732653271b072a0b370b3105310321063b853b731b782b6a2b5b1a5b275a17586736372a0728762b07171b072a0b3703170a0b7b0a7a2b572b5b1a571a5ba75b275a175
private theorem box30328_28_gram352_checked : box30328_28_gram352.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram350_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram352_run (by decide +kernel)

def box30328_28_gram350 : Tree 12 := .split 23 0x72a0637063b882b686a0a8538253a672a372a0726072a8b7827380738753a253a37253103210317053b731b7b370 5 7 (-178982696418779) box30328_28_gram351 box30328_28_gram352
private theorem box30328_28_gram350_checked : box30328_28_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram348_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram350_run box30328_28_gram350_left_eq box30328_28_gram350_right_eq box30328_28_gram351_checked box30328_28_gram352_checked

def box30328_28_gram348 : Tree 12 := .split 22 0xb3a0a37232a0a37232a0a37232a0a37232a071b072a0a372a072b07171b072a032a0a3704210b052a0512150 0 7 (85142843986937) box30328_28_gram349 box30328_28_gram350
private theorem box30328_28_gram348_checked : box30328_28_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram347_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram348_run box30328_28_gram348_left_eq box30328_28_gram348_right_eq box30328_28_gram349_checked box30328_28_gram350_checked

private def box30328_28_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram347_right.bind (run row30328Orientation.signs 9 0xb052a051a1b0b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_28_gram353_run0 : Option (Grid 12) := box30328_28_gram353_run0Rows.map Grid.ofRows
private theorem box30328_28_gram353_run0_eq : (box30328_28_gram347_right.bind (run row30328Orientation.signs 9 0xb052a051a1b0b2a072a0a0b5b0a5b0522150)) = box30328_28_gram353_run0 := by decide +kernel

private theorem box30328_28_gram353_run : box30328_28_gram347_right.bind (run row30328Orientation.signs 9 0xb052a051a1b0b2a072a0a0b5b0a5b0522150) = box30328_28_gram353_run0 :=
  box30328_28_gram353_run0_eq

private def box30328_28_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram353_run0 0 0 0 7 (85142843986937) false).map Grid.toRows)
private def box30328_28_gram353_left : Option (Grid 12) := box30328_28_gram353_leftRows.map Grid.ofRows
private theorem box30328_28_gram353_left_eq : splitChild? row30328Orientation.signs box30328_28_gram353_run0 0 0 0 7 (85142843986937) false = box30328_28_gram353_left := by decide +kernel

private def box30328_28_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram353_run0 0 0 0 7 (85142843986937) true).map Grid.toRows)
private def box30328_28_gram353_right : Option (Grid 12) := box30328_28_gram353_rightRows.map Grid.ofRows
private theorem box30328_28_gram353_right_eq : splitChild? row30328Orientation.signs box30328_28_gram353_run0 0 0 0 7 (85142843986937) true = box30328_28_gram353_right := by decide +kernel

private def box30328_28_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram353_left.bind (run row30328Orientation.signs 32 0x7086768587658073607386728762805260528532653287306587728682766385876580738653825353828762805285326532873063b882b680738653825353828052653263b882b686538253653263b8867382738753b310531032103170312071b065a0637032706072b052b271b07171b072a0))).map Grid.toRows)
private def box30328_28_gram354_run0 : Option (Grid 12) := box30328_28_gram354_run0Rows.map Grid.ofRows
private theorem box30328_28_gram354_run0_eq : (box30328_28_gram353_left.bind (run row30328Orientation.signs 32 0x7086768587658073607386728762805260528532653287306587728682766385876580738653825353828762805285326532873063b882b680738653825353828052653263b882b686538253653263b8867382738753b310531032103170312071b065a0637032706072b052b271b07171b072a0)) = box30328_28_gram354_run0 := by decide +kernel

private def box30328_28_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram354_run0.bind (run row30328Orientation.signs 26 0x70867685876580736073867287628052605285326532873065877286827663858765807386538253538287628052853265328730))).map Grid.toRows)
private def box30328_28_gram354_run32 : Option (Grid 12) := box30328_28_gram354_run32Rows.map Grid.ofRows
private theorem box30328_28_gram354_run32_eq : (box30328_28_gram354_run0.bind (run row30328Orientation.signs 26 0x70867685876580736073867287628052605285326532873065877286827663858765807386538253538287628052853265328730)) = box30328_28_gram354_run32 := by decide +kernel

private theorem box30328_28_gram354_run : box30328_28_gram353_left.bind (run row30328Orientation.signs 58 0x7086768587658073607386728762805260528532653287306587728682766385876580738653825353828762805285326532873063b882b680738653825353828052653263b882b686538253653263b8867382738753b310531032103170312071b065a0637032706072b052b271b07171b072a0) = box30328_28_gram354_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x7086768587658073607386728762805260528532653287306587728682766385876580738653825353828762805285326532873063b882b680738653825353828052653263b882b686538253653263b8867382738753b310531032103170312071b065a0637032706072b052b271b07171b072a0 box30328_28_gram354_run0_eq (box30328_28_gram354_run32_eq)

def box30328_28_gram354 : Tree 12 := .close 58 0x7086768587658073607386728762805260528532653287306587728682766385876580738653825353828762805285326532873063b882b680738653825353828052653263b882b686538253653263b8867382738753b310531032103170312071b065a0637032706072b052b271b07171b072a0
private theorem box30328_28_gram354_checked : box30328_28_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram353_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram354_run (by decide +kernel)

private def box30328_28_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram353_right.bind (run row30328Orientation.signs 3 0x3120a8b73270))).map Grid.toRows)
private def box30328_28_gram355_run0 : Option (Grid 12) := box30328_28_gram355_run0Rows.map Grid.ofRows
private theorem box30328_28_gram355_run0_eq : (box30328_28_gram353_right.bind (run row30328Orientation.signs 3 0x3120a8b73270)) = box30328_28_gram355_run0 := by decide +kernel

private theorem box30328_28_gram355_run : box30328_28_gram353_right.bind (run row30328Orientation.signs 3 0x3120a8b73270) = box30328_28_gram355_run0 :=
  box30328_28_gram355_run0_eq

private def box30328_28_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram355_run0 0 0 5 7 (-178982696418779) false).map Grid.toRows)
private def box30328_28_gram355_left : Option (Grid 12) := box30328_28_gram355_leftRows.map Grid.ofRows
private theorem box30328_28_gram355_left_eq : splitChild? row30328Orientation.signs box30328_28_gram355_run0 0 0 5 7 (-178982696418779) false = box30328_28_gram355_left := by decide +kernel

private def box30328_28_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram355_run0 0 0 5 7 (-178982696418779) true).map Grid.toRows)
private def box30328_28_gram355_right : Option (Grid 12) := box30328_28_gram355_rightRows.map Grid.ofRows
private theorem box30328_28_gram355_right_eq : splitChild? row30328Orientation.signs box30328_28_gram355_run0 0 0 5 7 (-178982696418779) true = box30328_28_gram355_right := by decide +kernel

private def box30328_28_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram355_left.bind (run row30328Orientation.signs 22 0x80738762805282b6825386b086a0321072b5b07582738073a8538753a672a372607253703270317072507150))).map Grid.toRows)
private def box30328_28_gram356_run0 : Option (Grid 12) := box30328_28_gram356_run0Rows.map Grid.ofRows
private theorem box30328_28_gram356_run0_eq : (box30328_28_gram355_left.bind (run row30328Orientation.signs 22 0x80738762805282b6825386b086a0321072b5b07582738073a8538753a672a372607253703270317072507150)) = box30328_28_gram356_run0 := by decide +kernel

private theorem box30328_28_gram356_run : box30328_28_gram355_left.bind (run row30328Orientation.signs 22 0x80738762805282b6825386b086a0321072b5b07582738073a8538753a672a372607253703270317072507150) = box30328_28_gram356_run0 :=
  box30328_28_gram356_run0_eq

def box30328_28_gram356 : Tree 12 := .close 22 0x80738762805282b6825386b086a0321072b5b07582738073a8538753a672a372607253703270317072507150
private theorem box30328_28_gram356_checked : box30328_28_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram356_run (by decide +kernel)

private def box30328_28_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram355_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b071b0b2a082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a370823072b5a0b5b1a571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_28_gram357_run0 : Option (Grid 12) := box30328_28_gram357_run0Rows.map Grid.ofRows
private theorem box30328_28_gram357_run0_eq : (box30328_28_gram355_right.bind (run row30328Orientation.signs 32 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b071b0b2a082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a370823072b5a0b5b1a571a5b0a5ba758073a85387535370)) = box30328_28_gram357_run0 := by decide +kernel

private def box30328_28_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram357_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b0))).map Grid.toRows)
private def box30328_28_gram357_run32 : Option (Grid 12) := box30328_28_gram357_run32Rows.map Grid.ofRows
private theorem box30328_28_gram357_run32_eq : (box30328_28_gram357_run0.bind (run row30328Orientation.signs 32 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b0)) = box30328_28_gram357_run32 := by decide +kernel

private def box30328_28_gram357_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram357_run32.bind (run row30328Orientation.signs 29 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a031703210))).map Grid.toRows)
private def box30328_28_gram357_run64 : Option (Grid 12) := box30328_28_gram357_run64Rows.map Grid.ofRows
private theorem box30328_28_gram357_run64_eq : (box30328_28_gram357_run32.bind (run row30328Orientation.signs 29 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a031703210)) = box30328_28_gram357_run64 := by decide +kernel

private theorem box30328_28_gram357_run : box30328_28_gram355_right.bind (run row30328Orientation.signs 93 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b071b0b2a082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a370823072b5a0b5b1a571a5b0a5ba758073a85387535370) = box30328_28_gram357_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b071b0b2a082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a370823072b5a0b5b1a571a5b0a5ba758073a85387535370 box30328_28_gram357_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b0 box30328_28_gram357_run32_eq (box30328_28_gram357_run64_eq))

def box30328_28_gram357 : Tree 12 := .close 93 0x327672b576856385b265658372638653538276328532653263708730321063b860b882b68073865360728762b05280526532b2a072a03170321063b853b782b6b3a5b0a586738753a25382536572a372a051a1b071b0b370637031705310321063b853b7a2b5a0b5b1a5b0a5867363a26072b052a051a6b0a1b071b0b2a082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a370823072b5a0b5b1a571a5b0a5ba758073a85387535370
private theorem box30328_28_gram357_checked : box30328_28_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram357_run (by decide +kernel)

def box30328_28_gram355 : Tree 12 := .split 3 0x3120a8b73270 5 7 (-178982696418779) box30328_28_gram356 box30328_28_gram357
private theorem box30328_28_gram355_checked : box30328_28_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram353_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram355_run box30328_28_gram355_left_eq box30328_28_gram355_right_eq box30328_28_gram356_checked box30328_28_gram357_checked

def box30328_28_gram353 : Tree 12 := .split 9 0xb052a051a1b0b2a072a0a0b5b0a5b0522150 0 7 (85142843986937) box30328_28_gram354 box30328_28_gram355
private theorem box30328_28_gram353_checked : box30328_28_gram353.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram347_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram353_run box30328_28_gram353_left_eq box30328_28_gram353_right_eq box30328_28_gram354_checked box30328_28_gram355_checked

def box30328_28_gram347 : Tree 12 := .split 45 0x72b571a56372a1b0b2a03270b052b071a051a1b071b0b2a072a0a0b571a5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (152780222060810) box30328_28_gram348 box30328_28_gram353
private theorem box30328_28_gram347_checked : box30328_28_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram339_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram347_run box30328_28_gram347_left_eq box30328_28_gram347_right_eq box30328_28_gram348_checked box30328_28_gram353_checked

def box30328_28_gram339 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram340 box30328_28_gram347
theorem box30328_28_gram339_checked : box30328_28_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram338_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram339_run box30328_28_gram339_left_eq box30328_28_gram339_right_eq box30328_28_gram340_checked box30328_28_gram347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
