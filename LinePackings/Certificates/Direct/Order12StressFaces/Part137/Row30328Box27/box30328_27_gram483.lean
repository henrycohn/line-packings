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
private theorem box30328_27_gram483_run : box30328_27_gram482_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram482_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram482_left

private def box30328_27_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_left 0 0 0 5 (186368748198401) false).map Grid.toRows)
private def box30328_27_gram483_left : Option (Grid 12) := box30328_27_gram483_leftRows.map Grid.ofRows
private theorem box30328_27_gram483_left_eq : splitChild? row30328Orientation.signs box30328_27_gram482_left 0 0 0 5 (186368748198401) false = box30328_27_gram483_left := by decide +kernel

private def box30328_27_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram482_left 0 0 0 5 (186368748198401) true).map Grid.toRows)
private def box30328_27_gram483_right : Option (Grid 12) := box30328_27_gram483_rightRows.map Grid.ofRows
private theorem box30328_27_gram483_right_eq : splitChild? row30328Orientation.signs box30328_27_gram482_left 0 0 0 5 (186368748198401) true = box30328_27_gram483_right := by decide +kernel

private theorem box30328_27_gram484_run : box30328_27_gram483_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram483_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram483_left

private def box30328_27_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram483_left 0 0 0 7 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram484_left : Option (Grid 12) := box30328_27_gram484_leftRows.map Grid.ofRows
private theorem box30328_27_gram484_left_eq : splitChild? row30328Orientation.signs box30328_27_gram483_left 0 0 0 7 (96003797649717) false = box30328_27_gram484_left := by decide +kernel

private def box30328_27_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram483_left 0 0 0 7 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram484_right : Option (Grid 12) := box30328_27_gram484_rightRows.map Grid.ofRows
private theorem box30328_27_gram484_right_eq : splitChild? row30328Orientation.signs box30328_27_gram483_left 0 0 0 7 (96003797649717) true = box30328_27_gram484_right := by decide +kernel

private theorem box30328_27_gram485_run : box30328_27_gram484_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram484_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram484_left

private def box30328_27_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram484_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram485_left : Option (Grid 12) := box30328_27_gram485_leftRows.map Grid.ofRows
private theorem box30328_27_gram485_left_eq : splitChild? row30328Orientation.signs box30328_27_gram484_left 0 0 5 7 (-188716769876642) false = box30328_27_gram485_left := by decide +kernel

private def box30328_27_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram484_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram485_right : Option (Grid 12) := box30328_27_gram485_rightRows.map Grid.ofRows
private theorem box30328_27_gram485_right_eq : splitChild? row30328Orientation.signs box30328_27_gram484_left 0 0 5 7 (-188716769876642) true = box30328_27_gram485_right := by decide +kernel

private def box30328_27_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram485_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram486_run0 : Option (Grid 12) := box30328_27_gram486_run0Rows.map Grid.ofRows
private theorem box30328_27_gram486_run0_eq : (box30328_27_gram485_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram486_run0 := by decide +kernel

private theorem box30328_27_gram486_run : box30328_27_gram485_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram486_run0 :=
  box30328_27_gram486_run0_eq

def box30328_27_gram486 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram486_checked : box30328_27_gram486.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram485_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram486_run (by decide +kernel)

private def box30328_27_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram485_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram487_run0 : Option (Grid 12) := box30328_27_gram487_run0Rows.map Grid.ofRows
private theorem box30328_27_gram487_run0_eq : (box30328_27_gram485_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_27_gram487_run0 := by decide +kernel

private theorem box30328_27_gram487_run : box30328_27_gram485_right.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_27_gram487_run0 :=
  box30328_27_gram487_run0_eq

private def box30328_27_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram487_run0 0 0 0 5 (175073129379815) false).map Grid.toRows)
private def box30328_27_gram487_left : Option (Grid 12) := box30328_27_gram487_leftRows.map Grid.ofRows
private theorem box30328_27_gram487_left_eq : splitChild? row30328Orientation.signs box30328_27_gram487_run0 0 0 0 5 (175073129379815) false = box30328_27_gram487_left := by decide +kernel

private def box30328_27_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram487_run0 0 0 0 5 (175073129379815) true).map Grid.toRows)
private def box30328_27_gram487_right : Option (Grid 12) := box30328_27_gram487_rightRows.map Grid.ofRows
private theorem box30328_27_gram487_right_eq : splitChild? row30328Orientation.signs box30328_27_gram487_run0 0 0 0 5 (175073129379815) true = box30328_27_gram487_right := by decide +kernel

private def box30328_27_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram487_left.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_27_gram488_run0 : Option (Grid 12) := box30328_27_gram488_run0Rows.map Grid.ofRows
private theorem box30328_27_gram488_run0_eq : (box30328_27_gram487_left.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_27_gram488_run0 := by decide +kernel

private theorem box30328_27_gram488_run : box30328_27_gram487_left.bind (run row30328Orientation.signs 32 0xa051a1b0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_27_gram488_run0 :=
  box30328_27_gram488_run0_eq

private def box30328_27_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram488_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram488_left : Option (Grid 12) := box30328_27_gram488_leftRows.map Grid.ofRows
private theorem box30328_27_gram488_left_eq : splitChild? row30328Orientation.signs box30328_27_gram488_run0 0 0 0 7 (84708178831131) false = box30328_27_gram488_left := by decide +kernel

private def box30328_27_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram488_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram488_right : Option (Grid 12) := box30328_27_gram488_rightRows.map Grid.ofRows
private theorem box30328_27_gram488_right_eq : splitChild? row30328Orientation.signs box30328_27_gram488_run0 0 0 0 7 (84708178831131) true = box30328_27_gram488_right := by decide +kernel

private def box30328_27_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram488_left.bind (run row30328Orientation.signs 7 0x312063703270607271b072a0a370))).map Grid.toRows)
private def box30328_27_gram489_run0 : Option (Grid 12) := box30328_27_gram489_run0Rows.map Grid.ofRows
private theorem box30328_27_gram489_run0_eq : (box30328_27_gram488_left.bind (run row30328Orientation.signs 7 0x312063703270607271b072a0a370)) = box30328_27_gram489_run0 := by decide +kernel

private theorem box30328_27_gram489_run : box30328_27_gram488_left.bind (run row30328Orientation.signs 7 0x312063703270607271b072a0a370) = box30328_27_gram489_run0 :=
  box30328_27_gram489_run0_eq

private def box30328_27_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram489_run0 0 0 5 7 (-178595161897176) false).map Grid.toRows)
private def box30328_27_gram489_left : Option (Grid 12) := box30328_27_gram489_leftRows.map Grid.ofRows
private theorem box30328_27_gram489_left_eq : splitChild? row30328Orientation.signs box30328_27_gram489_run0 0 0 5 7 (-178595161897176) false = box30328_27_gram489_left := by decide +kernel

private def box30328_27_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram489_run0 0 0 5 7 (-178595161897176) true).map Grid.toRows)
private def box30328_27_gram489_right : Option (Grid 12) := box30328_27_gram489_rightRows.map Grid.ofRows
private theorem box30328_27_gram489_right_eq : splitChild? row30328Orientation.signs box30328_27_gram489_run0 0 0 5 7 (-178595161897176) true = box30328_27_gram489_right := by decide +kernel

private def box30328_27_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram489_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram490_run0 : Option (Grid 12) := box30328_27_gram490_run0Rows.map Grid.ofRows
private theorem box30328_27_gram490_run0_eq : (box30328_27_gram489_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram490_run0 := by decide +kernel

private theorem box30328_27_gram490_run : box30328_27_gram489_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram490_run0 :=
  box30328_27_gram490_run0_eq

def box30328_27_gram490 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram490_checked : box30328_27_gram490.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram489_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram490_run (by decide +kernel)

private def box30328_27_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram489_right.bind (run row30328Orientation.signs 32 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a85387535370))).map Grid.toRows)
private def box30328_27_gram491_run0 : Option (Grid 12) := box30328_27_gram491_run0Rows.map Grid.ofRows
private theorem box30328_27_gram491_run0_eq : (box30328_27_gram489_right.bind (run row30328Orientation.signs 32 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a85387535370)) = box30328_27_gram491_run0 := by decide +kernel

private def box30328_27_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram491_run0.bind (run row30328Orientation.signs 32 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372))).map Grid.toRows)
private def box30328_27_gram491_run32 : Option (Grid 12) := box30328_27_gram491_run32Rows.map Grid.ofRows
private theorem box30328_27_gram491_run32_eq : (box30328_27_gram491_run0.bind (run row30328Orientation.signs 32 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372)) = box30328_27_gram491_run32 := by decide +kernel

private def box30328_27_gram491_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram491_run32.bind (run row30328Orientation.signs 31 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5))).map Grid.toRows)
private def box30328_27_gram491_run64 : Option (Grid 12) := box30328_27_gram491_run64Rows.map Grid.ofRows
private theorem box30328_27_gram491_run64_eq : (box30328_27_gram491_run32.bind (run row30328Orientation.signs 31 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5)) = box30328_27_gram491_run64 := by decide +kernel

private theorem box30328_27_gram491_run : box30328_27_gram489_right.bind (run row30328Orientation.signs 95 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a85387535370) = box30328_27_gram491_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a85387535370 box30328_27_gram491_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372 box30328_27_gram491_run32_eq (box30328_27_gram491_run64_eq))

def box30328_27_gram491 : Tree 12 := .close 95 0x50212160613061a9a6b5918465836073865353829872a6729172817260728762873285326532a1b071b072a063707630321063b881b782b692a6a2b5b3a5b1a587538653825397a2a6726572a0726072b052b071a051a6b0a1b071b0b2a072a0b370637031706520b3105310321063b8b3a792a6a2b5b1a58673a672a372a0726072b052b071a051a6b0a1b071b0b2a082a072a0b3703270317063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a85387535370
private theorem box30328_27_gram491_checked : box30328_27_gram491.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram489_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram491_run (by decide +kernel)

def box30328_27_gram489 : Tree 12 := .split 7 0x312063703270607271b072a0a370 5 7 (-178595161897176) box30328_27_gram490 box30328_27_gram491
private theorem box30328_27_gram489_checked : box30328_27_gram489.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram488_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram489_run box30328_27_gram489_left_eq box30328_27_gram489_right_eq box30328_27_gram490_checked box30328_27_gram491_checked

private def box30328_27_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram488_right.bind (run row30328Orientation.signs 32 0x652060b86587b087b0a57083807380528750873082b68073875386538253805265325310321063b882b6865382536570b37063703170312063b8b3a586738273875365726072b35263705370327072507150))).map Grid.toRows)
private def box30328_27_gram492_run0 : Option (Grid 12) := box30328_27_gram492_run0Rows.map Grid.ofRows
private theorem box30328_27_gram492_run0_eq : (box30328_27_gram488_right.bind (run row30328Orientation.signs 32 0x652060b86587b087b0a57083807380528750873082b68073875386538253805265325310321063b882b6865382536570b37063703170312063b8b3a586738273875365726072b35263705370327072507150)) = box30328_27_gram492_run0 := by decide +kernel

private def box30328_27_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram492_run0.bind (run row30328Orientation.signs 9 0x652060b86587b087b0a57083807380528750))).map Grid.toRows)
private def box30328_27_gram492_run32 : Option (Grid 12) := box30328_27_gram492_run32Rows.map Grid.ofRows
private theorem box30328_27_gram492_run32_eq : (box30328_27_gram492_run0.bind (run row30328Orientation.signs 9 0x652060b86587b087b0a57083807380528750)) = box30328_27_gram492_run32 := by decide +kernel

private theorem box30328_27_gram492_run : box30328_27_gram488_right.bind (run row30328Orientation.signs 41 0x652060b86587b087b0a57083807380528750873082b68073875386538253805265325310321063b882b6865382536570b37063703170312063b8b3a586738273875365726072b35263705370327072507150) = box30328_27_gram492_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x652060b86587b087b0a57083807380528750873082b68073875386538253805265325310321063b882b6865382536570b37063703170312063b8b3a586738273875365726072b35263705370327072507150 box30328_27_gram492_run0_eq (box30328_27_gram492_run32_eq)

def box30328_27_gram492 : Tree 12 := .close 41 0x652060b86587b087b0a57083807380528750873082b68073875386538253805265325310321063b882b6865382536570b37063703170312063b8b3a586738273875365726072b35263705370327072507150
private theorem box30328_27_gram492_checked : box30328_27_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram488_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram492_run (by decide +kernel)

def box30328_27_gram488 : Tree 12 := .split 32 0xa051a1b0a0b5b0a56072b052a051a1b0b2a072a0a0b5b0a56372b052a051a1b0b2a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (84708178831131) box30328_27_gram489 box30328_27_gram492
private theorem box30328_27_gram488_checked : box30328_27_gram488.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram487_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram488_run box30328_27_gram488_left_eq box30328_27_gram488_right_eq box30328_27_gram489_checked box30328_27_gram492_checked

private def box30328_27_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram487_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram493_run0 : Option (Grid 12) := box30328_27_gram493_run0Rows.map Grid.ofRows
private theorem box30328_27_gram493_run0_eq : (box30328_27_gram487_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram493_run0 := by decide +kernel

private theorem box30328_27_gram493_run : box30328_27_gram487_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram493_run0 :=
  box30328_27_gram493_run0_eq

def box30328_27_gram493 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram493_checked : box30328_27_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram487_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram493_run (by decide +kernel)

def box30328_27_gram487 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (175073129379815) box30328_27_gram488 box30328_27_gram493
private theorem box30328_27_gram487_checked : box30328_27_gram487.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram485_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram487_run box30328_27_gram487_left_eq box30328_27_gram487_right_eq box30328_27_gram488_checked box30328_27_gram493_checked

def box30328_27_gram485 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram486 box30328_27_gram487
private theorem box30328_27_gram485_checked : box30328_27_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram484_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram485_run box30328_27_gram485_left_eq box30328_27_gram485_right_eq box30328_27_gram486_checked box30328_27_gram487_checked

private def box30328_27_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram484_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram494_run0 : Option (Grid 12) := box30328_27_gram494_run0Rows.map Grid.ofRows
private theorem box30328_27_gram494_run0_eq : (box30328_27_gram484_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram494_run0 := by decide +kernel

private theorem box30328_27_gram494_run : box30328_27_gram484_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram494_run0 :=
  box30328_27_gram494_run0_eq

def box30328_27_gram494 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram494_checked : box30328_27_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram484_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram494_run (by decide +kernel)

def box30328_27_gram484 : Tree 12 := .split 0 0x0 0 7 (96003797649717) box30328_27_gram485 box30328_27_gram494
private theorem box30328_27_gram484_checked : box30328_27_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram483_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram484_run box30328_27_gram484_left_eq box30328_27_gram484_right_eq box30328_27_gram485_checked box30328_27_gram494_checked

private def box30328_27_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram483_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram495_run0 : Option (Grid 12) := box30328_27_gram495_run0Rows.map Grid.ofRows
private theorem box30328_27_gram495_run0_eq : (box30328_27_gram483_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram495_run0 := by decide +kernel

private theorem box30328_27_gram495_run : box30328_27_gram483_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram495_run0 :=
  box30328_27_gram495_run0_eq

def box30328_27_gram495 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram495_checked : box30328_27_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram483_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram495_run (by decide +kernel)

def box30328_27_gram483 : Tree 12 := .split 0 0x0 0 5 (186368748198401) box30328_27_gram484 box30328_27_gram495
theorem box30328_27_gram483_checked : box30328_27_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram482_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram483_run box30328_27_gram483_left_eq box30328_27_gram483_right_eq box30328_27_gram484_checked box30328_27_gram495_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
