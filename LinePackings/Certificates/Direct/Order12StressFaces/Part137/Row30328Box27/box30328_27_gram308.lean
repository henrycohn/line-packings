module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram240_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30328_27_gram308_run0 : Option (Grid 12) := box30328_27_gram308_run0Rows.map Grid.ofRows
private theorem box30328_27_gram308_run0_eq : (box30328_27_gram240_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_27_gram308_run0 := by decide +kernel

private theorem box30328_27_gram308_run : box30328_27_gram240_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_27_gram308_run0 :=
  box30328_27_gram308_run0_eq

private def box30328_27_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_run0 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram308_left : Option (Grid 12) := box30328_27_gram308_leftRows.map Grid.ofRows
private theorem box30328_27_gram308_left_eq : splitChild? row30328Orientation.signs box30328_27_gram308_run0 0 0 0 7 (96003797649717) false = box30328_27_gram308_left := by decide +kernel

private def box30328_27_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_run0 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram308_right : Option (Grid 12) := box30328_27_gram308_rightRows.map Grid.ofRows
private theorem box30328_27_gram308_right_eq : splitChild? row30328Orientation.signs box30328_27_gram308_run0 0 0 0 7 (96003797649717) true = box30328_27_gram308_right := by decide +kernel

private theorem box30328_27_gram309_run : box30328_27_gram308_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram308_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram308_left

private def box30328_27_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram309_left : Option (Grid 12) := box30328_27_gram309_leftRows.map Grid.ofRows
private theorem box30328_27_gram309_left_eq : splitChild? row30328Orientation.signs box30328_27_gram308_left 0 0 5 7 (-188716769876642) false = box30328_27_gram309_left := by decide +kernel

private def box30328_27_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram309_right : Option (Grid 12) := box30328_27_gram309_rightRows.map Grid.ofRows
private theorem box30328_27_gram309_right_eq : splitChild? row30328Orientation.signs box30328_27_gram308_left 0 0 5 7 (-188716769876642) true = box30328_27_gram309_right := by decide +kernel

private def box30328_27_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram309_left.bind (run row30328Orientation.signs 12 0xa1b072b5b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram310_run0 : Option (Grid 12) := box30328_27_gram310_run0Rows.map Grid.ofRows
private theorem box30328_27_gram310_run0_eq : (box30328_27_gram309_left.bind (run row30328Orientation.signs 12 0xa1b072b5b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_27_gram310_run0 := by decide +kernel

private theorem box30328_27_gram310_run : box30328_27_gram309_left.bind (run row30328Orientation.signs 12 0xa1b072b5b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_27_gram310_run0 :=
  box30328_27_gram310_run0_eq

private def box30328_27_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram310_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram310_left : Option (Grid 12) := box30328_27_gram310_leftRows.map Grid.ofRows
private theorem box30328_27_gram310_left_eq : splitChild? row30328Orientation.signs box30328_27_gram310_run0 0 0 0 5 (152481891742644) false = box30328_27_gram310_left := by decide +kernel

private def box30328_27_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram310_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram310_right : Option (Grid 12) := box30328_27_gram310_rightRows.map Grid.ofRows
private theorem box30328_27_gram310_right_eq : splitChild? row30328Orientation.signs box30328_27_gram310_run0 0 0 0 5 (152481891742644) true = box30328_27_gram310_right := by decide +kernel

private def box30328_27_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram310_left.bind (run row30328Orientation.signs 8 0xb3a0a370ba50a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram311_run0 : Option (Grid 12) := box30328_27_gram311_run0Rows.map Grid.ofRows
private theorem box30328_27_gram311_run0_eq : (box30328_27_gram310_left.bind (run row30328Orientation.signs 8 0xb3a0a370ba50a0b5b0a5b052a0512150)) = box30328_27_gram311_run0 := by decide +kernel

private theorem box30328_27_gram311_run : box30328_27_gram310_left.bind (run row30328Orientation.signs 8 0xb3a0a370ba50a0b5b0a5b052a0512150) = box30328_27_gram311_run0 :=
  box30328_27_gram311_run0_eq

private def box30328_27_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram311_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram311_left : Option (Grid 12) := box30328_27_gram311_leftRows.map Grid.ofRows
private theorem box30328_27_gram311_left_eq : splitChild? row30328Orientation.signs box30328_27_gram311_run0 0 0 0 7 (84708178831131) false = box30328_27_gram311_left := by decide +kernel

private def box30328_27_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram311_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram311_right : Option (Grid 12) := box30328_27_gram311_rightRows.map Grid.ofRows
private theorem box30328_27_gram311_right_eq : splitChild? row30328Orientation.signs box30328_27_gram311_run0 0 0 0 7 (84708178831131) true = box30328_27_gram311_right := by decide +kernel

private def box30328_27_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram311_left.bind (run row30328Orientation.signs 4 0xb37071b0b3a0a370))).map Grid.toRows)
private def box30328_27_gram312_run0 : Option (Grid 12) := box30328_27_gram312_run0Rows.map Grid.ofRows
private theorem box30328_27_gram312_run0_eq : (box30328_27_gram311_left.bind (run row30328Orientation.signs 4 0xb37071b0b3a0a370)) = box30328_27_gram312_run0 := by decide +kernel

private theorem box30328_27_gram312_run : box30328_27_gram311_left.bind (run row30328Orientation.signs 4 0xb37071b0b3a0a370) = box30328_27_gram312_run0 :=
  box30328_27_gram312_run0_eq

private def box30328_27_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram312_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram312_left : Option (Grid 12) := box30328_27_gram312_leftRows.map Grid.ofRows
private theorem box30328_27_gram312_left_eq : splitChild? row30328Orientation.signs box30328_27_gram312_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram312_left := by decide +kernel

private def box30328_27_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram312_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram312_right : Option (Grid 12) := box30328_27_gram312_rightRows.map Grid.ofRows
private theorem box30328_27_gram312_right_eq : splitChild? row30328Orientation.signs box30328_27_gram312_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram312_right := by decide +kernel

private def box30328_27_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram312_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram313_run0 : Option (Grid 12) := box30328_27_gram313_run0Rows.map Grid.ofRows
private theorem box30328_27_gram313_run0_eq : (box30328_27_gram312_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram313_run0 := by decide +kernel

private theorem box30328_27_gram313_run : box30328_27_gram312_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram313_run0 :=
  box30328_27_gram313_run0_eq

def box30328_27_gram313 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram313_checked : box30328_27_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram312_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram313_run (by decide +kernel)

private def box30328_27_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram312_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728730813082b68653825397a2805272a063b882b692a68273807387538653a25363a2a372a6b065b063705310321086ba53b7a853a672a37263726072a1b072a032a0b370317053b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram314_run0 : Option (Grid 12) := box30328_27_gram314_run0Rows.map Grid.ofRows
private theorem box30328_27_gram314_run0_eq : (box30328_27_gram312_right.bind (run row30328Orientation.signs 32 0x61a991849872917261728730813082b68653825397a2805272a063b882b692a68273807387538653a25363a2a372a6b065b063705310321086ba53b7a853a672a37263726072a1b072a032a0b370317053b731b772b5a0b571a5b0a5ba75)) = box30328_27_gram314_run0 := by decide +kernel

private def box30328_27_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram314_run0.bind (run row30328Orientation.signs 15 0x61a991849872917261728730813082b68653825397a2805272a063b882b6))).map Grid.toRows)
private def box30328_27_gram314_run32 : Option (Grid 12) := box30328_27_gram314_run32Rows.map Grid.ofRows
private theorem box30328_27_gram314_run32_eq : (box30328_27_gram314_run0.bind (run row30328Orientation.signs 15 0x61a991849872917261728730813082b68653825397a2805272a063b882b6)) = box30328_27_gram314_run32 := by decide +kernel

private theorem box30328_27_gram314_run : box30328_27_gram312_right.bind (run row30328Orientation.signs 47 0x61a991849872917261728730813082b68653825397a2805272a063b882b692a68273807387538653a25363a2a372a6b065b063705310321086ba53b7a853a672a37263726072a1b072a032a0b370317053b731b772b5a0b571a5b0a5ba75) = box30328_27_gram314_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x61a991849872917261728730813082b68653825397a2805272a063b882b692a68273807387538653a25363a2a372a6b065b063705310321086ba53b7a853a672a37263726072a1b072a032a0b370317053b731b772b5a0b571a5b0a5ba75 box30328_27_gram314_run0_eq (box30328_27_gram314_run32_eq)

def box30328_27_gram314 : Tree 12 := .close 47 0x61a991849872917261728730813082b68653825397a2805272a063b882b692a68273807387538653a25363a2a372a6b065b063705310321086ba53b7a853a672a37263726072a1b072a032a0b370317053b731b772b5a0b571a5b0a5ba75
private theorem box30328_27_gram314_checked : box30328_27_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram312_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram314_run (by decide +kernel)

def box30328_27_gram312 : Tree 12 := .split 4 0xb37071b0b3a0a370 5 7 (-198838377856108) box30328_27_gram313 box30328_27_gram314
private theorem box30328_27_gram312_checked : box30328_27_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram311_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram312_run box30328_27_gram312_left_eq box30328_27_gram312_right_eq box30328_27_gram313_checked box30328_27_gram314_checked

private def box30328_27_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram311_right.bind (run row30328Orientation.signs 15 0x86a082a053b782738073a8538753a672607232a0b370a370537072507150))).map Grid.toRows)
private def box30328_27_gram315_run0 : Option (Grid 12) := box30328_27_gram315_run0Rows.map Grid.ofRows
private theorem box30328_27_gram315_run0_eq : (box30328_27_gram311_right.bind (run row30328Orientation.signs 15 0x86a082a053b782738073a8538753a672607232a0b370a370537072507150)) = box30328_27_gram315_run0 := by decide +kernel

private theorem box30328_27_gram315_run : box30328_27_gram311_right.bind (run row30328Orientation.signs 15 0x86a082a053b782738073a8538753a672607232a0b370a370537072507150) = box30328_27_gram315_run0 :=
  box30328_27_gram315_run0_eq

private def box30328_27_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram315_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram315_left : Option (Grid 12) := box30328_27_gram315_leftRows.map Grid.ofRows
private theorem box30328_27_gram315_left_eq : splitChild? row30328Orientation.signs box30328_27_gram315_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram315_left := by decide +kernel

private def box30328_27_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram315_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram315_right : Option (Grid 12) := box30328_27_gram315_rightRows.map Grid.ofRows
private theorem box30328_27_gram315_right_eq : splitChild? row30328Orientation.signs box30328_27_gram315_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram315_right := by decide +kernel

private def box30328_27_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram315_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram316_run0 : Option (Grid 12) := box30328_27_gram316_run0Rows.map Grid.ofRows
private theorem box30328_27_gram316_run0_eq : (box30328_27_gram315_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram316_run0 := by decide +kernel

private theorem box30328_27_gram316_run : box30328_27_gram315_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram316_run0 :=
  box30328_27_gram316_run0_eq

def box30328_27_gram316 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram316_checked : box30328_27_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram316_run (by decide +kernel)

private def box30328_27_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram315_right.bind (run row30328Orientation.signs 32 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b06370321063b843b853b782b68653825365b2a672637261726072a8b074b086a0b2a032a0b370a370317063b831b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_27_gram317_run0 : Option (Grid 12) := box30328_27_gram317_run0Rows.map Grid.ofRows
private theorem box30328_27_gram317_run0_eq : (box30328_27_gram315_right.bind (run row30328Orientation.signs 32 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b06370321063b843b853b782b68653825365b2a672637261726072a8b074b086a0b2a032a0b370a370317063b831b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_27_gram317_run0 := by decide +kernel

private def box30328_27_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram317_run0.bind (run row30328Orientation.signs 25 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b0))).map Grid.toRows)
private def box30328_27_gram317_run32 : Option (Grid 12) := box30328_27_gram317_run32Rows.map Grid.ofRows
private theorem box30328_27_gram317_run32_eq : (box30328_27_gram317_run0.bind (run row30328Orientation.signs 25 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b0)) = box30328_27_gram317_run32 := by decide +kernel

private theorem box30328_27_gram317_run : box30328_27_gram315_right.bind (run row30328Orientation.signs 57 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b06370321063b843b853b782b68653825365b2a672637261726072a8b074b086a0b2a032a0b370a370317063b831b772b5a0b571a5b0a5ba758073a85387535370) = box30328_27_gram317_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b06370321063b843b853b782b68653825365b2a672637261726072a8b074b086a0b2a032a0b370a370317063b831b772b5a0b571a5b0a5ba758073a85387535370 box30328_27_gram317_run0_eq (box30328_27_gram317_run32_eq)

def box30328_27_gram317 : Tree 12 := .close 57 0x619491849872917264717480875081508730813064a9748397a28052a480873082b692a68653a2538253a3728052a6b065b06370321063b843b853b782b68653825365b2a672637261726072a8b074b086a0b2a032a0b370a370317063b831b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_27_gram317_checked : box30328_27_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram317_run (by decide +kernel)

def box30328_27_gram315 : Tree 12 := .split 15 0x86a082a053b782738073a8538753a672607232a0b370a370537072507150 5 7 (-198838377856108) box30328_27_gram316 box30328_27_gram317
private theorem box30328_27_gram315_checked : box30328_27_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram315_run box30328_27_gram315_left_eq box30328_27_gram315_right_eq box30328_27_gram316_checked box30328_27_gram317_checked

def box30328_27_gram311 : Tree 12 := .split 8 0xb3a0a370ba50a0b5b0a5b052a0512150 0 7 (84708178831131) box30328_27_gram312 box30328_27_gram315
private theorem box30328_27_gram311_checked : box30328_27_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram310_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram311_run box30328_27_gram311_left_eq box30328_27_gram311_right_eq box30328_27_gram312_checked box30328_27_gram315_checked

private def box30328_27_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram310_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram318_run0 : Option (Grid 12) := box30328_27_gram318_run0Rows.map Grid.ofRows
private theorem box30328_27_gram318_run0_eq : (box30328_27_gram310_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram318_run0 := by decide +kernel

private theorem box30328_27_gram318_run : box30328_27_gram310_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram318_run0 :=
  box30328_27_gram318_run0_eq

def box30328_27_gram318 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram318_checked : box30328_27_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram318_run (by decide +kernel)

def box30328_27_gram310 : Tree 12 := .split 12 0xa1b072b5b2a0a0b571a5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (152481891742644) box30328_27_gram311 box30328_27_gram318
private theorem box30328_27_gram310_checked : box30328_27_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram310_run box30328_27_gram310_left_eq box30328_27_gram310_right_eq box30328_27_gram311_checked box30328_27_gram318_checked

private def box30328_27_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram309_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram319_run0 : Option (Grid 12) := box30328_27_gram319_run0Rows.map Grid.ofRows
private theorem box30328_27_gram319_run0_eq : (box30328_27_gram309_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_27_gram319_run0 := by decide +kernel

private def box30328_27_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram319_run0.bind (run row30328Orientation.signs 7 0x72b571a5a1b0b2a0b0a56372a072))).map Grid.toRows)
private def box30328_27_gram319_run32 : Option (Grid 12) := box30328_27_gram319_run32Rows.map Grid.ofRows
private theorem box30328_27_gram319_run32_eq : (box30328_27_gram319_run0.bind (run row30328Orientation.signs 7 0x72b571a5a1b0b2a0b0a56372a072)) = box30328_27_gram319_run32 := by decide +kernel

private theorem box30328_27_gram319_run : box30328_27_gram309_right.bind (run row30328Orientation.signs 39 0x72b571a5a1b0b2a0b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_27_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x72b571a5a1b0b2a0b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_27_gram319_run0_eq (box30328_27_gram319_run32_eq)

private def box30328_27_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram319_run32 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram319_left : Option (Grid 12) := box30328_27_gram319_leftRows.map Grid.ofRows
private theorem box30328_27_gram319_left_eq : splitChild? row30328Orientation.signs box30328_27_gram319_run32 0 0 0 5 (152481891742644) false = box30328_27_gram319_left := by decide +kernel

private def box30328_27_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram319_run32 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram319_right : Option (Grid 12) := box30328_27_gram319_rightRows.map Grid.ofRows
private theorem box30328_27_gram319_right_eq : splitChild? row30328Orientation.signs box30328_27_gram319_run32 0 0 0 5 (152481891742644) true = box30328_27_gram319_right := by decide +kernel

private def box30328_27_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram319_left.bind (run row30328Orientation.signs 19 0x31b7b3a0a37232a0a37232a0a37232a0a072b07171b072a0a072b07171b0a372b052a0512150))).map Grid.toRows)
private def box30328_27_gram320_run0 : Option (Grid 12) := box30328_27_gram320_run0Rows.map Grid.ofRows
private theorem box30328_27_gram320_run0_eq : (box30328_27_gram319_left.bind (run row30328Orientation.signs 19 0x31b7b3a0a37232a0a37232a0a37232a0a072b07171b072a0a072b07171b0a372b052a0512150)) = box30328_27_gram320_run0 := by decide +kernel

private theorem box30328_27_gram320_run : box30328_27_gram319_left.bind (run row30328Orientation.signs 19 0x31b7b3a0a37232a0a37232a0a37232a0a072b07171b072a0a072b07171b0a372b052a0512150) = box30328_27_gram320_run0 :=
  box30328_27_gram320_run0_eq

private def box30328_27_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram320_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram320_left : Option (Grid 12) := box30328_27_gram320_leftRows.map Grid.ofRows
private theorem box30328_27_gram320_left_eq : splitChild? row30328Orientation.signs box30328_27_gram320_run0 0 0 0 7 (84708178831131) false = box30328_27_gram320_left := by decide +kernel

private def box30328_27_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram320_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram320_right : Option (Grid 12) := box30328_27_gram320_rightRows.map Grid.ofRows
private theorem box30328_27_gram320_right_eq : splitChild? row30328Orientation.signs box30328_27_gram320_run0 0 0 0 7 (84708178831131) true = box30328_27_gram320_right := by decide +kernel

private def box30328_27_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram320_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873271b097a082b68653825390a292a6867382738753a253a672a3726372a6b076b065b0a1b072a05310321031b7a0726072b07171b072a0ba70b370a270b17031707120))).map Grid.toRows)
private def box30328_27_gram321_run0 : Option (Grid 12) := box30328_27_gram321_run0Rows.map Grid.ofRows
private theorem box30328_27_gram321_run0_eq : (box30328_27_gram320_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873271b097a082b68653825390a292a6867382738753a253a672a3726372a6b076b065b0a1b072a05310321031b7a0726072b07171b072a0ba70b370a270b17031707120)) = box30328_27_gram321_run0 := by decide +kernel

private def box30328_27_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram321_run0.bind (run row30328Orientation.signs 9 0x61a9918498729172817261728762873271b0))).map Grid.toRows)
private def box30328_27_gram321_run32 : Option (Grid 12) := box30328_27_gram321_run32Rows.map Grid.ofRows
private theorem box30328_27_gram321_run32_eq : (box30328_27_gram321_run0.bind (run row30328Orientation.signs 9 0x61a9918498729172817261728762873271b0)) = box30328_27_gram321_run32 := by decide +kernel

private theorem box30328_27_gram321_run : box30328_27_gram320_left.bind (run row30328Orientation.signs 41 0x61a9918498729172817261728762873271b097a082b68653825390a292a6867382738753a253a672a3726372a6b076b065b0a1b072a05310321031b7a0726072b07171b072a0ba70b370a270b17031707120) = box30328_27_gram321_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x61a9918498729172817261728762873271b097a082b68653825390a292a6867382738753a253a672a3726372a6b076b065b0a1b072a05310321031b7a0726072b07171b072a0ba70b370a270b17031707120 box30328_27_gram321_run0_eq (box30328_27_gram321_run32_eq)

def box30328_27_gram321 : Tree 12 := .close 41 0x61a9918498729172817261728762873271b097a082b68653825390a292a6867382738753a253a672a3726372a6b076b065b0a1b072a05310321031b7a0726072b07171b072a0ba70b370a270b17031707120
private theorem box30328_27_gram321_checked : box30328_27_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram320_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram321_run (by decide +kernel)

private def box30328_27_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram320_right.bind (run row30328Orientation.signs 32 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b68672876260528732653263b882b686538672637272a063b882b686a065a0a853a2538253a672a372a072607272a08230a8b780738753a253a3725310321053b7b3703170))).map Grid.toRows)
private def box30328_27_gram322_run0 : Option (Grid 12) := box30328_27_gram322_run0Rows.map Grid.ofRows
private theorem box30328_27_gram322_run0_eq : (box30328_27_gram320_right.bind (run row30328Orientation.signs 32 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b68672876260528732653263b882b686538672637272a063b882b686a065a0a853a2538253a672a372a072607272a08230a8b780738753a253a3725310321053b7b3703170)) = box30328_27_gram322_run0 := by decide +kernel

private def box30328_27_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram322_run0.bind (run row30328Orientation.signs 28 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b686728762))).map Grid.toRows)
private def box30328_27_gram322_run32 : Option (Grid 12) := box30328_27_gram322_run32Rows.map Grid.ofRows
private theorem box30328_27_gram322_run32_eq : (box30328_27_gram322_run0.bind (run row30328Orientation.signs 28 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b686728762)) = box30328_27_gram322_run32 := by decide +kernel

private theorem box30328_27_gram322_run : box30328_27_gram320_right.bind (run row30328Orientation.signs 60 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b68672876260528732653263b882b686538672637272a063b882b686a065a0a853a2538253a672a372a072607272a08230a8b780738753a253a3725310321053b7b3703170) = box30328_27_gram322_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b68672876260528732653263b882b686538672637272a063b882b686a065a0a853a2538253a672a372a072607272a08230a8b780738753a253a3725310321053b7b3703170 box30328_27_gram322_run0_eq (box30328_27_gram322_run32_eq)

def box30328_27_gram322 : Tree 12 := .close 60 0x85208276768572858073867280528532653272a0873063b865878276876580738653a2538253538280528732653265b063b882b68672876260528732653263b882b686538672637272a063b882b686a065a0a853a2538253a672a372a072607272a08230a8b780738753a253a3725310321053b7b3703170
private theorem box30328_27_gram322_checked : box30328_27_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram320_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram322_run (by decide +kernel)

def box30328_27_gram320 : Tree 12 := .split 19 0x31b7b3a0a37232a0a37232a0a37232a0a072b07171b072a0a072b07171b0a372b052a0512150 0 7 (84708178831131) box30328_27_gram321 box30328_27_gram322
private theorem box30328_27_gram320_checked : box30328_27_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram319_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram320_run box30328_27_gram320_left_eq box30328_27_gram320_right_eq box30328_27_gram321_checked box30328_27_gram322_checked

private def box30328_27_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram319_right.bind (run row30328Orientation.signs 6 0x6072b052a051a1b0a0b52150))).map Grid.toRows)
private def box30328_27_gram323_run0 : Option (Grid 12) := box30328_27_gram323_run0Rows.map Grid.ofRows
private theorem box30328_27_gram323_run0_eq : (box30328_27_gram319_right.bind (run row30328Orientation.signs 6 0x6072b052a051a1b0a0b52150)) = box30328_27_gram323_run0 := by decide +kernel

private theorem box30328_27_gram323_run : box30328_27_gram319_right.bind (run row30328Orientation.signs 6 0x6072b052a051a1b0a0b52150) = box30328_27_gram323_run0 :=
  box30328_27_gram323_run0_eq

private def box30328_27_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram323_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram323_left : Option (Grid 12) := box30328_27_gram323_leftRows.map Grid.ofRows
private theorem box30328_27_gram323_left_eq : splitChild? row30328Orientation.signs box30328_27_gram323_run0 0 0 0 7 (84708178831131) false = box30328_27_gram323_left := by decide +kernel

private def box30328_27_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram323_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram323_right : Option (Grid 12) := box30328_27_gram323_rightRows.map Grid.ofRows
private theorem box30328_27_gram323_right_eq : splitChild? row30328Orientation.signs box30328_27_gram323_run0 0 0 0 7 (84708178831131) true = box30328_27_gram323_right := by decide +kernel

private def box30328_27_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram323_left.bind (run row30328Orientation.signs 32 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753a253a372a1725310321053b765b071b072a0b370637031703172a0726072b052b271b071a05171b065a0b3a072a0a3703270a172a072b052b271b07171b072a0))).map Grid.toRows)
private def box30328_27_gram324_run0 : Option (Grid 12) := box30328_27_gram324_run0Rows.map Grid.ofRows
private theorem box30328_27_gram324_run0_eq : (box30328_27_gram323_left.bind (run row30328Orientation.signs 32 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753a253a372a1725310321053b765b071b072a0b370637031703172a0726072b052b271b071a05171b065a0b3a072a0a3703270a172a072b052b271b07171b072a0)) = box30328_27_gram324_run0 := by decide +kernel

private def box30328_27_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram324_run0.bind (run row30328Orientation.signs 32 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753))).map Grid.toRows)
private def box30328_27_gram324_run32 : Option (Grid 12) := box30328_27_gram324_run32Rows.map Grid.ofRows
private theorem box30328_27_gram324_run32_eq : (box30328_27_gram324_run0.bind (run row30328Orientation.signs 32 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753)) = box30328_27_gram324_run32 := by decide +kernel

private def box30328_27_gram324_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram324_run32.bind (run row30328Orientation.signs 28 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b663858073))).map Grid.toRows)
private def box30328_27_gram324_run64 : Option (Grid 12) := box30328_27_gram324_run64Rows.map Grid.ofRows
private theorem box30328_27_gram324_run64_eq : (box30328_27_gram324_run32.bind (run row30328Orientation.signs 28 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b663858073)) = box30328_27_gram324_run64 := by decide +kernel

private theorem box30328_27_gram324_run : box30328_27_gram323_left.bind (run row30328Orientation.signs 92 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753a253a372a1725310321053b765b071b072a0b370637031703172a0726072b052b271b071a05171b065a0b3a072a0a3703270a172a072b052b271b07171b072a0) = box30328_27_gram324_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753a253a372a1725310321053b765b071b072a0b370637031703172a0726072b052b271b071a05171b065a0b3a072a0a3703270a172a072b052b271b07171b072a0 box30328_27_gram324_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753 box30328_27_gram324_run32_eq (box30328_27_gram324_run64_eq))

def box30328_27_gram324 : Tree 12 := .close 92 0x634164313180815064a9638565838073a65386535382a3726172876280528532653272a0a480a8706370a850a8308730658782b6638580738653a25382535382a372a072607287628052873285326532a05172a0637063b843b882b68653a2538253a372a172a07260726532a051405163b8867382738753a253a372a1725310321053b765b071b072a0b370637031703172a0726072b052b271b071a05171b065a0b3a072a0a3703270a172a072b052b271b07171b072a0
private theorem box30328_27_gram324_checked : box30328_27_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram324_run (by decide +kernel)

private def box30328_27_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram323_right.bind (run row30328Orientation.signs 1 0x6370))).map Grid.toRows)
private def box30328_27_gram325_run0 : Option (Grid 12) := box30328_27_gram325_run0Rows.map Grid.ofRows
private theorem box30328_27_gram325_run0_eq : (box30328_27_gram323_right.bind (run row30328Orientation.signs 1 0x6370)) = box30328_27_gram325_run0 := by decide +kernel

private theorem box30328_27_gram325_run : box30328_27_gram323_right.bind (run row30328Orientation.signs 1 0x6370) = box30328_27_gram325_run0 :=
  box30328_27_gram325_run0_eq

private def box30328_27_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram325_run0 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram325_left : Option (Grid 12) := box30328_27_gram325_leftRows.map Grid.ofRows
private theorem box30328_27_gram325_left_eq : splitChild? row30328Orientation.signs box30328_27_gram325_run0 0 0 5 7 (-178595161897176) false = box30328_27_gram325_left := by decide +kernel

private def box30328_27_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram325_run0 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram325_right : Option (Grid 12) := box30328_27_gram325_rightRows.map Grid.ofRows
private theorem box30328_27_gram325_right_eq : splitChild? row30328Orientation.signs box30328_27_gram325_run0 0 0 5 7 (-178595161897176) true = box30328_27_gram325_right := by decide +kernel

private def box30328_27_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram325_left.bind (run row30328Orientation.signs 29 0x8073805285708750873082b6805286b082b68653825365b06570637063b8b0a5ba7586738273807387536072b352b052b2715370327072507150))).map Grid.toRows)
private def box30328_27_gram326_run0 : Option (Grid 12) := box30328_27_gram326_run0Rows.map Grid.ofRows
private theorem box30328_27_gram326_run0_eq : (box30328_27_gram325_left.bind (run row30328Orientation.signs 29 0x8073805285708750873082b6805286b082b68653825365b06570637063b8b0a5ba7586738273807387536072b352b052b2715370327072507150)) = box30328_27_gram326_run0 := by decide +kernel

private theorem box30328_27_gram326_run : box30328_27_gram325_left.bind (run row30328Orientation.signs 29 0x8073805285708750873082b6805286b082b68653825365b06570637063b8b0a5ba7586738273807387536072b352b052b2715370327072507150) = box30328_27_gram326_run0 :=
  box30328_27_gram326_run0_eq

def box30328_27_gram326 : Tree 12 := .close 29 0x8073805285708750873082b6805286b082b68653825365b06570637063b8b0a5ba7586738273807387536072b352b052b2715370327072507150
private theorem box30328_27_gram326_checked : box30328_27_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram325_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram326_run (by decide +kernel)

private def box30328_27_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram325_right.bind (run row30328Orientation.signs 32 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0a6b082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a37032708230a8b772b5a0b571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_27_gram327_run0 : Option (Grid 12) := box30328_27_gram327_run0Rows.map Grid.ofRows
private theorem box30328_27_gram327_run0_eq : (box30328_27_gram325_right.bind (run row30328Orientation.signs 32 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0a6b082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a37032708230a8b772b5a0b571a5b0a5ba758073a85387535370)) = box30328_27_gram327_run0 := by decide +kernel

private def box30328_27_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram327_run0.bind (run row30328Orientation.signs 28 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0))).map Grid.toRows)
private def box30328_27_gram327_run32 : Option (Grid 12) := box30328_27_gram327_run32Rows.map Grid.ofRows
private theorem box30328_27_gram327_run32_eq : (box30328_27_gram327_run0.bind (run row30328Orientation.signs 28 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0)) = box30328_27_gram327_run32 := by decide +kernel

private theorem box30328_27_gram327_run : box30328_27_gram325_right.bind (run row30328Orientation.signs 60 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0a6b082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a37032708230a8b772b5a0b571a5b0a5ba758073a85387535370) = box30328_27_gram327_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0a6b082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a37032708230a8b772b5a0b571a5b0a5ba758073a85387535370 box30328_27_gram327_run0_eq (box30328_27_gram327_run32_eq)

def box30328_27_gram327 : Tree 12 := .close 60 0x852082b680738653657287628052653272a0637063b882b6b3a586738753a2538253a3726072a051a1b05310321063b853b7867363a287b0a6b082a072a0b37063703170a2b5a0b5b1a5b0a531726072b052a051a1b071b0b3a0b2a072a0a37032708230a8b772b5a0b571a5b0a5ba758073a85387535370
private theorem box30328_27_gram327_checked : box30328_27_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram325_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram327_run (by decide +kernel)

def box30328_27_gram325 : Tree 12 := .split 1 0x6370 5 7 (-178595161897176) box30328_27_gram326 box30328_27_gram327
private theorem box30328_27_gram325_checked : box30328_27_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram323_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram325_run box30328_27_gram325_left_eq box30328_27_gram325_right_eq box30328_27_gram326_checked box30328_27_gram327_checked

def box30328_27_gram323 : Tree 12 := .split 6 0x6072b052a051a1b0a0b52150 0 7 (84708178831131) box30328_27_gram324 box30328_27_gram325
private theorem box30328_27_gram323_checked : box30328_27_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram319_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram323_run box30328_27_gram323_left_eq box30328_27_gram323_right_eq box30328_27_gram324_checked box30328_27_gram325_checked

def box30328_27_gram319 : Tree 12 := .split 39 0x72b571a5a1b0b2a0b0a56372a072b052a051a1b0b2a072a0327072b5a0b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (152481891742644) box30328_27_gram320 box30328_27_gram323
private theorem box30328_27_gram319_checked : box30328_27_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram309_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram319_run box30328_27_gram319_left_eq box30328_27_gram319_right_eq box30328_27_gram320_checked box30328_27_gram323_checked

def box30328_27_gram309 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram310 box30328_27_gram319
private theorem box30328_27_gram309_checked : box30328_27_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram308_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram309_run box30328_27_gram309_left_eq box30328_27_gram309_right_eq box30328_27_gram310_checked box30328_27_gram319_checked

private theorem box30328_27_gram328_run : box30328_27_gram308_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram308_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram308_right

private def box30328_27_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_right 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram328_left : Option (Grid 12) := box30328_27_gram328_leftRows.map Grid.ofRows
private theorem box30328_27_gram328_left_eq : splitChild? row30328Orientation.signs box30328_27_gram308_right 0 0 5 7 (-188716769876642) false = box30328_27_gram328_left := by decide +kernel

private def box30328_27_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram308_right 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram328_right : Option (Grid 12) := box30328_27_gram328_rightRows.map Grid.ofRows
private theorem box30328_27_gram328_right_eq : splitChild? row30328Orientation.signs box30328_27_gram308_right 0 0 5 7 (-188716769876642) true = box30328_27_gram328_right := by decide +kernel

private def box30328_27_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram328_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram329_run0 : Option (Grid 12) := box30328_27_gram329_run0Rows.map Grid.ofRows
private theorem box30328_27_gram329_run0_eq : (box30328_27_gram328_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram329_run0 := by decide +kernel

private theorem box30328_27_gram329_run : box30328_27_gram328_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram329_run0 :=
  box30328_27_gram329_run0_eq

def box30328_27_gram329 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram329_checked : box30328_27_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram328_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram329_run (by decide +kernel)

private def box30328_27_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram328_right.bind (run row30328Orientation.signs 32 0x72b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram330_run0 : Option (Grid 12) := box30328_27_gram330_run0Rows.map Grid.ofRows
private theorem box30328_27_gram330_run0_eq : (box30328_27_gram328_right.bind (run row30328Orientation.signs 32 0x72b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_27_gram330_run0 := by decide +kernel

private def box30328_27_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram330_run0.bind (run row30328Orientation.signs 1 0x72b5))).map Grid.toRows)
private def box30328_27_gram330_run32 : Option (Grid 12) := box30328_27_gram330_run32Rows.map Grid.ofRows
private theorem box30328_27_gram330_run32_eq : (box30328_27_gram330_run0.bind (run row30328Orientation.signs 1 0x72b5)) = box30328_27_gram330_run32 := by decide +kernel

private theorem box30328_27_gram330_run : box30328_27_gram328_right.bind (run row30328Orientation.signs 33 0x72b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_27_gram330_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x72b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_27_gram330_run0_eq (box30328_27_gram330_run32_eq)

private def box30328_27_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram330_run32 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram330_left : Option (Grid 12) := box30328_27_gram330_leftRows.map Grid.ofRows
private theorem box30328_27_gram330_left_eq : splitChild? row30328Orientation.signs box30328_27_gram330_run32 0 0 0 5 (152481891742644) false = box30328_27_gram330_left := by decide +kernel

private def box30328_27_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram330_run32 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram330_right : Option (Grid 12) := box30328_27_gram330_rightRows.map Grid.ofRows
private theorem box30328_27_gram330_right_eq : splitChild? row30328Orientation.signs box30328_27_gram330_run32 0 0 0 5 (152481891742644) true = box30328_27_gram330_right := by decide +kernel

private def box30328_27_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram330_left.bind (run row30328Orientation.signs 8 0xa0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_27_gram331_run0 : Option (Grid 12) := box30328_27_gram331_run0Rows.map Grid.ofRows
private theorem box30328_27_gram331_run0_eq : (box30328_27_gram330_left.bind (run row30328Orientation.signs 8 0xa0b571a5b0a5b052a051a1b0b2a02150)) = box30328_27_gram331_run0 := by decide +kernel

private theorem box30328_27_gram331_run : box30328_27_gram330_left.bind (run row30328Orientation.signs 8 0xa0b571a5b0a5b052a051a1b0b2a02150) = box30328_27_gram331_run0 :=
  box30328_27_gram331_run0_eq

private def box30328_27_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram331_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram331_left : Option (Grid 12) := box30328_27_gram331_leftRows.map Grid.ofRows
private theorem box30328_27_gram331_left_eq : splitChild? row30328Orientation.signs box30328_27_gram331_run0 0 0 0 7 (107299416468302) false = box30328_27_gram331_left := by decide +kernel

private def box30328_27_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram331_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram331_right : Option (Grid 12) := box30328_27_gram331_rightRows.map Grid.ofRows
private theorem box30328_27_gram331_right_eq : splitChild? row30328Orientation.signs box30328_27_gram331_run0 0 0 0 7 (107299416468302) true = box30328_27_gram331_right := by decide +kernel

private def box30328_27_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram331_left.bind (run row30328Orientation.signs 5 0xb370312071b0b3a0a370))).map Grid.toRows)
private def box30328_27_gram332_run0 : Option (Grid 12) := box30328_27_gram332_run0Rows.map Grid.ofRows
private theorem box30328_27_gram332_run0_eq : (box30328_27_gram331_left.bind (run row30328Orientation.signs 5 0xb370312071b0b3a0a370)) = box30328_27_gram332_run0 := by decide +kernel

private theorem box30328_27_gram332_run : box30328_27_gram331_left.bind (run row30328Orientation.signs 5 0xb370312071b0b3a0a370) = box30328_27_gram332_run0 :=
  box30328_27_gram332_run0_eq

private def box30328_27_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram332_run0 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram332_left : Option (Grid 12) := box30328_27_gram332_leftRows.map Grid.ofRows
private theorem box30328_27_gram332_left_eq : splitChild? row30328Orientation.signs box30328_27_gram332_run0 0 0 5 7 (-178595161897176) false = box30328_27_gram332_left := by decide +kernel

private def box30328_27_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram332_run0 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram332_right : Option (Grid 12) := box30328_27_gram332_rightRows.map Grid.ofRows
private theorem box30328_27_gram332_right_eq : splitChild? row30328Orientation.signs box30328_27_gram332_run0 0 0 5 7 (-178595161897176) true = box30328_27_gram332_right := by decide +kernel

private def box30328_27_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram332_left.bind (run row30328Orientation.signs 32 0x60526587876560736532873063b880738672637287628052873282b6825386a0321053b7a6726072a8b0b37031708230a8b731b772b5a0b571a5b0a5ba758073a85387535370327072507150))).map Grid.toRows)
private def box30328_27_gram333_run0 : Option (Grid 12) := box30328_27_gram333_run0Rows.map Grid.ofRows
private theorem box30328_27_gram333_run0_eq : (box30328_27_gram332_left.bind (run row30328Orientation.signs 32 0x60526587876560736532873063b880738672637287628052873282b6825386a0321053b7a6726072a8b0b37031708230a8b731b772b5a0b571a5b0a5ba758073a85387535370327072507150)) = box30328_27_gram333_run0 := by decide +kernel

private def box30328_27_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram333_run0.bind (run row30328Orientation.signs 6 0x605265878765607365328730))).map Grid.toRows)
private def box30328_27_gram333_run32 : Option (Grid 12) := box30328_27_gram333_run32Rows.map Grid.ofRows
private theorem box30328_27_gram333_run32_eq : (box30328_27_gram333_run0.bind (run row30328Orientation.signs 6 0x605265878765607365328730)) = box30328_27_gram333_run32 := by decide +kernel

private theorem box30328_27_gram333_run : box30328_27_gram332_left.bind (run row30328Orientation.signs 38 0x60526587876560736532873063b880738672637287628052873282b6825386a0321053b7a6726072a8b0b37031708230a8b731b772b5a0b571a5b0a5ba758073a85387535370327072507150) = box30328_27_gram333_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60526587876560736532873063b880738672637287628052873282b6825386a0321053b7a6726072a8b0b37031708230a8b731b772b5a0b571a5b0a5ba758073a85387535370327072507150 box30328_27_gram333_run0_eq (box30328_27_gram333_run32_eq)

def box30328_27_gram333 : Tree 12 := .close 38 0x60526587876560736532873063b880738672637287628052873282b6825386a0321053b7a6726072a8b0b37031708230a8b731b772b5a0b571a5b0a5ba758073a85387535370327072507150
private theorem box30328_27_gram333_checked : box30328_27_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram333_run (by decide +kernel)

private def box30328_27_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram332_right.bind (run row30328Orientation.signs 32 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762653272a063b882b6a2538253a37286a065a082305310321053b78073a8538753a6726372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram334_run0 : Option (Grid 12) := box30328_27_gram334_run0Rows.map Grid.ofRows
private theorem box30328_27_gram334_run0_eq : (box30328_27_gram332_right.bind (run row30328Orientation.signs 32 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762653272a063b882b6a2538253a37286a065a082305310321053b78073a8538753a6726372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_27_gram334_run0 := by decide +kernel

private def box30328_27_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram334_run0.bind (run row30328Orientation.signs 25 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762))).map Grid.toRows)
private def box30328_27_gram334_run32 : Option (Grid 12) := box30328_27_gram334_run32Rows.map Grid.ofRows
private theorem box30328_27_gram334_run32_eq : (box30328_27_gram334_run0.bind (run row30328Orientation.signs 25 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762)) = box30328_27_gram334_run32 := by decide +kernel

private theorem box30328_27_gram334_run : box30328_27_gram332_right.bind (run row30328Orientation.signs 57 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762653272a063b882b6a2538253a37286a065a082305310321053b78073a8538753a6726372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_27_gram334_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762653272a063b882b6a2538253a37286a065a082305310321053b78073a8538753a6726372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_27_gram334_run0_eq (box30328_27_gram334_run32_eq)

def box30328_27_gram334 : Tree 12 := .close 57 0x8520827676856583807372635382657263728762805287328532653286b072a063b882b680738653a253a372637260728762653272a063b882b6a2538253a37286a065a082305310321053b78073a8538753a6726372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_27_gram334_checked : box30328_27_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram332_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram334_run (by decide +kernel)

def box30328_27_gram332 : Tree 12 := .split 5 0xb370312071b0b3a0a370 5 7 (-178595161897176) box30328_27_gram333 box30328_27_gram334
private theorem box30328_27_gram332_checked : box30328_27_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram331_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram332_run box30328_27_gram332_left_eq box30328_27_gram332_right_eq box30328_27_gram333_checked box30328_27_gram334_checked

private def box30328_27_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram331_right.bind (run row30328Orientation.signs 32 0x763063b86073865360526370652063b8658360738653653232a063b8a37286a065a032a06370a3726052a8b0b370a8b78073a8538753a67265726372b3a0a3705370327072507230))).map Grid.toRows)
private def box30328_27_gram335_run0 : Option (Grid 12) := box30328_27_gram335_run0Rows.map Grid.ofRows
private theorem box30328_27_gram335_run0_eq : (box30328_27_gram331_right.bind (run row30328Orientation.signs 32 0x763063b86073865360526370652063b8658360738653653232a063b8a37286a065a032a06370a3726052a8b0b370a8b78073a8538753a67265726372b3a0a3705370327072507230)) = box30328_27_gram335_run0 := by decide +kernel

private def box30328_27_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram335_run0.bind (run row30328Orientation.signs 4 0x763063b860738653))).map Grid.toRows)
private def box30328_27_gram335_run32 : Option (Grid 12) := box30328_27_gram335_run32Rows.map Grid.ofRows
private theorem box30328_27_gram335_run32_eq : (box30328_27_gram335_run0.bind (run row30328Orientation.signs 4 0x763063b860738653)) = box30328_27_gram335_run32 := by decide +kernel

private theorem box30328_27_gram335_run : box30328_27_gram331_right.bind (run row30328Orientation.signs 36 0x763063b86073865360526370652063b8658360738653653232a063b8a37286a065a032a06370a3726052a8b0b370a8b78073a8538753a67265726372b3a0a3705370327072507230) = box30328_27_gram335_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b86073865360526370652063b8658360738653653232a063b8a37286a065a032a06370a3726052a8b0b370a8b78073a8538753a67265726372b3a0a3705370327072507230 box30328_27_gram335_run0_eq (box30328_27_gram335_run32_eq)

def box30328_27_gram335 : Tree 12 := .close 36 0x763063b86073865360526370652063b8658360738653653232a063b8a37286a065a032a06370a3726052a8b0b370a8b78073a8538753a67265726372b3a0a3705370327072507230
private theorem box30328_27_gram335_checked : box30328_27_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram331_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram335_run (by decide +kernel)

def box30328_27_gram331 : Tree 12 := .split 8 0xa0b571a5b0a5b052a051a1b0b2a02150 0 7 (107299416468302) box30328_27_gram332 box30328_27_gram335
private theorem box30328_27_gram331_checked : box30328_27_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram330_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram331_run box30328_27_gram331_left_eq box30328_27_gram331_right_eq box30328_27_gram332_checked box30328_27_gram335_checked

private def box30328_27_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram330_right.bind (run row30328Orientation.signs 25 0xa0b5b052a051a1b0b2a082a0a0b5b0a5a853b052a051a1b0b2a0a3708230a8b7a0b5b0a580738753b052a051a1b053703270))).map Grid.toRows)
private def box30328_27_gram336_run0 : Option (Grid 12) := box30328_27_gram336_run0Rows.map Grid.ofRows
private theorem box30328_27_gram336_run0_eq : (box30328_27_gram330_right.bind (run row30328Orientation.signs 25 0xa0b5b052a051a1b0b2a082a0a0b5b0a5a853b052a051a1b0b2a0a3708230a8b7a0b5b0a580738753b052a051a1b053703270)) = box30328_27_gram336_run0 := by decide +kernel

private theorem box30328_27_gram336_run : box30328_27_gram330_right.bind (run row30328Orientation.signs 25 0xa0b5b052a051a1b0b2a082a0a0b5b0a5a853b052a051a1b0b2a0a3708230a8b7a0b5b0a580738753b052a051a1b053703270) = box30328_27_gram336_run0 :=
  box30328_27_gram336_run0_eq

private def box30328_27_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram336_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram336_left : Option (Grid 12) := box30328_27_gram336_leftRows.map Grid.ofRows
private theorem box30328_27_gram336_left_eq : splitChild? row30328Orientation.signs box30328_27_gram336_run0 0 0 0 7 (107299416468302) false = box30328_27_gram336_left := by decide +kernel

private def box30328_27_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram336_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram336_right : Option (Grid 12) := box30328_27_gram336_rightRows.map Grid.ofRows
private theorem box30328_27_gram336_right_eq : splitChild? row30328Orientation.signs box30328_27_gram336_run0 0 0 0 7 (107299416468302) true = box30328_27_gram336_right := by decide +kernel

private def box30328_27_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram336_left.bind (run row30328Orientation.signs 32 0x80738052875082508276807380528750873082b686728052873082b686728052873082b6805286a082b6a8b086a08073a85387538253a672607232a0a37053707250))).map Grid.toRows)
private def box30328_27_gram337_run0 : Option (Grid 12) := box30328_27_gram337_run0Rows.map Grid.ofRows
private theorem box30328_27_gram337_run0_eq : (box30328_27_gram336_left.bind (run row30328Orientation.signs 32 0x80738052875082508276807380528750873082b686728052873082b686728052873082b6805286a082b6a8b086a08073a85387538253a672607232a0a37053707250)) = box30328_27_gram337_run0 := by decide +kernel

private def box30328_27_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram337_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_27_gram337_run32 : Option (Grid 12) := box30328_27_gram337_run32Rows.map Grid.ofRows
private theorem box30328_27_gram337_run32_eq : (box30328_27_gram337_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_27_gram337_run32 := by decide +kernel

private theorem box30328_27_gram337_run : box30328_27_gram336_left.bind (run row30328Orientation.signs 33 0x80738052875082508276807380528750873082b686728052873082b686728052873082b6805286a082b6a8b086a08073a85387538253a672607232a0a37053707250) = box30328_27_gram337_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x80738052875082508276807380528750873082b686728052873082b686728052873082b6805286a082b6a8b086a08073a85387538253a672607232a0a37053707250 box30328_27_gram337_run0_eq (box30328_27_gram337_run32_eq)

def box30328_27_gram337 : Tree 12 := .close 33 0x80738052875082508276807380528750873082b686728052873082b686728052873082b6805286a082b6a8b086a08073a85387538253a672607232a0a37053707250
private theorem box30328_27_gram337_checked : box30328_27_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram336_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram337_run (by decide +kernel)

private def box30328_27_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram336_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram338_run0 : Option (Grid 12) := box30328_27_gram338_run0Rows.map Grid.ofRows
private theorem box30328_27_gram338_run0_eq : (box30328_27_gram336_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram338_run0 := by decide +kernel

private theorem box30328_27_gram338_run : box30328_27_gram336_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram338_run0 :=
  box30328_27_gram338_run0_eq

def box30328_27_gram338 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram338_checked : box30328_27_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram336_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram338_run (by decide +kernel)

def box30328_27_gram336 : Tree 12 := .split 25 0xa0b5b052a051a1b0b2a082a0a0b5b0a5a853b052a051a1b0b2a0a3708230a8b7a0b5b0a580738753b052a051a1b053703270 0 7 (107299416468302) box30328_27_gram337 box30328_27_gram338
private theorem box30328_27_gram336_checked : box30328_27_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram330_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram336_run box30328_27_gram336_left_eq box30328_27_gram336_right_eq box30328_27_gram337_checked box30328_27_gram338_checked

def box30328_27_gram330 : Tree 12 := .split 33 0x72b5b052b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (152481891742644) box30328_27_gram331 box30328_27_gram336
private theorem box30328_27_gram330_checked : box30328_27_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram330_run box30328_27_gram330_left_eq box30328_27_gram330_right_eq box30328_27_gram331_checked box30328_27_gram336_checked

def box30328_27_gram328 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram329 box30328_27_gram330
private theorem box30328_27_gram328_checked : box30328_27_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram308_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram328_run box30328_27_gram328_left_eq box30328_27_gram328_right_eq box30328_27_gram329_checked box30328_27_gram330_checked

def box30328_27_gram308 : Tree 12 := .split 1 0x4051 0 7 (96003797649717) box30328_27_gram309 box30328_27_gram328
theorem box30328_27_gram308_checked : box30328_27_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram308_run box30328_27_gram308_left_eq box30328_27_gram308_right_eq box30328_27_gram309_checked box30328_27_gram328_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
