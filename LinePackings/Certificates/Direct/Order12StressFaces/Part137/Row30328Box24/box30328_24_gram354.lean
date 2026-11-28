module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram353_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_24_gram354_run0 : Option (Grid 12) := box30328_24_gram354_run0Rows.map Grid.ofRows
private theorem box30328_24_gram354_run0_eq : (box30328_24_gram353_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_24_gram354_run0 := by decide +kernel

private theorem box30328_24_gram354_run : box30328_24_gram353_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_24_gram354_run0 :=
  box30328_24_gram354_run0_eq

private def box30328_24_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram354_run0 0 0 0 7 (49315370295797) false).map Grid.toRows)
private def box30328_24_gram354_left : Option (Grid 12) := box30328_24_gram354_leftRows.map Grid.ofRows
private theorem box30328_24_gram354_left_eq : splitChild? row30328Orientation.signs box30328_24_gram354_run0 0 0 0 7 (49315370295797) false = box30328_24_gram354_left := by decide +kernel

private def box30328_24_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram354_run0 0 0 0 7 (49315370295797) true).map Grid.toRows)
private def box30328_24_gram354_right : Option (Grid 12) := box30328_24_gram354_rightRows.map Grid.ofRows
private theorem box30328_24_gram354_right_eq : splitChild? row30328Orientation.signs box30328_24_gram354_run0 0 0 0 7 (49315370295797) true = box30328_24_gram354_right := by decide +kernel

private def box30328_24_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram354_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_24_gram355_run0 : Option (Grid 12) := box30328_24_gram355_run0Rows.map Grid.ofRows
private theorem box30328_24_gram355_run0_eq : (box30328_24_gram354_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_24_gram355_run0 := by decide +kernel

private theorem box30328_24_gram355_run : box30328_24_gram354_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_24_gram355_run0 :=
  box30328_24_gram355_run0_eq

private def box30328_24_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram355_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram355_left : Option (Grid 12) := box30328_24_gram355_leftRows.map Grid.ofRows
private theorem box30328_24_gram355_left_eq : splitChild? row30328Orientation.signs box30328_24_gram355_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram355_left := by decide +kernel

private def box30328_24_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram355_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram355_right : Option (Grid 12) := box30328_24_gram355_rightRows.map Grid.ofRows
private theorem box30328_24_gram355_right_eq : splitChild? row30328Orientation.signs box30328_24_gram355_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram355_right := by decide +kernel

private def box30328_24_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram355_left.bind (run row30328Orientation.signs 17 0x50b770b5b075b052b271b0717150721071a5b0a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram356_run0 : Option (Grid 12) := box30328_24_gram356_run0Rows.map Grid.ofRows
private theorem box30328_24_gram356_run0_eq : (box30328_24_gram355_left.bind (run row30328Orientation.signs 17 0x50b770b5b075b052b271b0717150721071a5b0a5a1727120721072b5b2a571a5ba75)) = box30328_24_gram356_run0 := by decide +kernel

private theorem box30328_24_gram356_run : box30328_24_gram355_left.bind (run row30328Orientation.signs 17 0x50b770b5b075b052b271b0717150721071a5b0a5a1727120721072b5b2a571a5ba75) = box30328_24_gram356_run0 :=
  box30328_24_gram356_run0_eq

def box30328_24_gram356 : Tree 12 := .close 17 0x50b770b5b075b052b271b0717150721071a5b0a5a1727120721072b5b2a571a5ba75
private theorem box30328_24_gram356_checked : box30328_24_gram356.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram355_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram356_run (by decide +kernel)

private def box30328_24_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram355_right.bind (run row30328Orientation.signs 15 0xb710b0a771a5b075a172b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_24_gram357_run0 : Option (Grid 12) := box30328_24_gram357_run0Rows.map Grid.ofRows
private theorem box30328_24_gram357_run0_eq : (box30328_24_gram355_right.bind (run row30328Orientation.signs 15 0xb710b0a771a5b075a172b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_24_gram357_run0 := by decide +kernel

private theorem box30328_24_gram357_run : box30328_24_gram355_right.bind (run row30328Orientation.signs 15 0xb710b0a771a5b075a172b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_24_gram357_run0 :=
  box30328_24_gram357_run0_eq

def box30328_24_gram357 : Tree 12 := .close 15 0xb710b0a771a5b075a172b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_24_gram357_checked : box30328_24_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram355_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram357_run (by decide +kernel)

def box30328_24_gram355 : Tree 12 := .split 2 0x72a07120 5 7 (-146494155052863) box30328_24_gram356 box30328_24_gram357
private theorem box30328_24_gram355_checked : box30328_24_gram355.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram354_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram355_run box30328_24_gram355_left_eq box30328_24_gram355_right_eq box30328_24_gram356_checked box30328_24_gram357_checked

private theorem box30328_24_gram358_run : box30328_24_gram354_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram354_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram354_right

private def box30328_24_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram354_right 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram358_left : Option (Grid 12) := box30328_24_gram358_leftRows.map Grid.ofRows
private theorem box30328_24_gram358_left_eq : splitChild? row30328Orientation.signs box30328_24_gram354_right 0 0 5 7 (-146494155052863) false = box30328_24_gram358_left := by decide +kernel

private def box30328_24_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram354_right 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram358_right : Option (Grid 12) := box30328_24_gram358_rightRows.map Grid.ofRows
private theorem box30328_24_gram358_right_eq : splitChild? row30328Orientation.signs box30328_24_gram354_right 0 0 5 7 (-146494155052863) true = box30328_24_gram358_right := by decide +kernel

private def box30328_24_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram358_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram359_run0 : Option (Grid 12) := box30328_24_gram359_run0Rows.map Grid.ofRows
private theorem box30328_24_gram359_run0_eq : (box30328_24_gram358_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_24_gram359_run0 := by decide +kernel

private theorem box30328_24_gram359_run : box30328_24_gram358_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_24_gram359_run0 :=
  box30328_24_gram359_run0_eq

private def box30328_24_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram359_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram359_left : Option (Grid 12) := box30328_24_gram359_leftRows.map Grid.ofRows
private theorem box30328_24_gram359_left_eq : splitChild? row30328Orientation.signs box30328_24_gram359_run0 0 0 0 5 (174315018758163) false = box30328_24_gram359_left := by decide +kernel

private def box30328_24_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram359_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram359_right : Option (Grid 12) := box30328_24_gram359_rightRows.map Grid.ofRows
private theorem box30328_24_gram359_right_eq : splitChild? row30328Orientation.signs box30328_24_gram359_run0 0 0 0 5 (174315018758163) true = box30328_24_gram359_right := by decide +kernel

private def box30328_24_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram359_left.bind (run row30328Orientation.signs 32 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6a2b570b5867590a2a6726572a3723172a0726072b052b271b071a0513270b17021707120721092a6a2b572b571a5b275a175a672a172b052b271712072102150))).map Grid.toRows)
private def box30328_24_gram360_run0 : Option (Grid 12) := box30328_24_gram360_run0Rows.map Grid.ofRows
private theorem box30328_24_gram360_run0_eq : (box30328_24_gram359_left.bind (run row30328Orientation.signs 32 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6a2b570b5867590a2a6726572a3723172a0726072b052b271b071a0513270b17021707120721092a6a2b572b571a5b275a175a672a172b052b271712072102150)) = box30328_24_gram360_run0 := by decide +kernel

private def box30328_24_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram360_run0.bind (run row30328Orientation.signs 26 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6))).map Grid.toRows)
private def box30328_24_gram360_run32 : Option (Grid 12) := box30328_24_gram360_run32Rows.map Grid.ofRows
private theorem box30328_24_gram360_run32_eq : (box30328_24_gram360_run0.bind (run row30328Orientation.signs 26 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6)) = box30328_24_gram360_run32 := by decide +kernel

private theorem box30328_24_gram360_run : box30328_24_gram359_left.bind (run row30328Orientation.signs 58 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6a2b570b5867590a2a6726572a3723172a0726072b052b271b071a0513270b17021707120721092a6a2b572b571a5b275a175a672a172b052b271712072102150) = box30328_24_gram360_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6a2b570b5867590a2a6726572a3723172a0726072b052b271b071a0513270b17021707120721092a6a2b572b571a5b275a175a672a172b052b271712072102150 box30328_24_gram360_run0_eq (box30328_24_gram360_run32_eq)

def box30328_24_gram360 : Tree 12 := .close 58 0x631061a963b831b771a58653657263725372917261726072a6b076b075b0a1b071b097a053a072a032a0ba70b370b310531092a6a2b570b5867590a2a6726572a3723172a0726072b052b271b071a0513270b17021707120721092a6a2b572b571a5b275a175a672a172b052b271712072102150
private theorem box30328_24_gram360_checked : box30328_24_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram359_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram360_run (by decide +kernel)

private def box30328_24_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram359_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a3726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_24_gram361_run0 : Option (Grid 12) := box30328_24_gram361_run0Rows.map Grid.ofRows
private theorem box30328_24_gram361_run0_eq : (box30328_24_gram359_right.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a3726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_24_gram361_run0 := by decide +kernel

private def box30328_24_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram361_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a372))).map Grid.toRows)
private def box30328_24_gram361_run32 : Option (Grid 12) := box30328_24_gram361_run32Rows.map Grid.ofRows
private theorem box30328_24_gram361_run32_eq : (box30328_24_gram361_run0.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a372)) = box30328_24_gram361_run32 := by decide +kernel

private def box30328_24_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram361_run32.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0))).map Grid.toRows)
private def box30328_24_gram361_run64 : Option (Grid 12) := box30328_24_gram361_run64Rows.map Grid.ofRows
private theorem box30328_24_gram361_run64_eq : (box30328_24_gram361_run32.bind (run row30328Orientation.signs 32 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0)) = box30328_24_gram361_run64 := by decide +kernel

private def box30328_24_gram361_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram361_run64.bind (run row30328Orientation.signs 16 0x6194918498729172817261728732643197a064a082a072a032a063703160a830))).map Grid.toRows)
private def box30328_24_gram361_run96 : Option (Grid 12) := box30328_24_gram361_run96Rows.map Grid.ofRows
private theorem box30328_24_gram361_run96_eq : (box30328_24_gram361_run64.bind (run row30328Orientation.signs 16 0x6194918498729172817261728732643197a064a082a072a032a063703160a830)) = box30328_24_gram361_run96 := by decide +kernel

private theorem box30328_24_gram361_run : box30328_24_gram359_right.bind (run row30328Orientation.signs 112 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a3726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_24_gram361_run96 :=
  run_from_eq row30328Orientation.signs 32 80 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a3726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_24_gram361_run0_eq (run_from_eq row30328Orientation.signs 32 48 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a372 box30328_24_gram361_run32_eq (run_from_eq row30328Orientation.signs 32 16 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0 box30328_24_gram361_run64_eq (box30328_24_gram361_run96_eq)))

def box30328_24_gram361 : Tree 12 := .close 112 0x6194918498729172817261728732643197a064a082a072a032a063703160a830873061a963b843b881b731b782b680b692a6a2b5b1a587658073a853865390a2a6726572a372a17291726072b052b271a451a0514051a6b0a1b071b072a032a0ba70b370b310531063b831b7a2b5b1a5a1758765867397a26172a072b05254b1b271b071a05165b0a1b071b072a06370b31092a6a2b5b1a58765a6726572a3726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b571a5a172a0726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_24_gram361_checked : box30328_24_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram359_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram361_run (by decide +kernel)

def box30328_24_gram359 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (174315018758163) box30328_24_gram360 box30328_24_gram361
private theorem box30328_24_gram359_checked : box30328_24_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram358_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram359_run box30328_24_gram359_left_eq box30328_24_gram359_right_eq box30328_24_gram360_checked box30328_24_gram361_checked

private def box30328_24_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram358_right.bind (run row30328Orientation.signs 32 0xb0a7b075a075b052b2715071a05171b07210b1a571a5a175a172b052b0712170712072b5b275b27172a0712072b571a5b0a5a051a1b7b2a6a672a072712072b57210b2a672a671a57120a6b772b5a1b5ba75))).map Grid.toRows)
private def box30328_24_gram362_run0 : Option (Grid 12) := box30328_24_gram362_run0Rows.map Grid.ofRows
private theorem box30328_24_gram362_run0_eq : (box30328_24_gram358_right.bind (run row30328Orientation.signs 32 0xb0a7b075a075b052b2715071a05171b07210b1a571a5a175a172b052b0712170712072b5b275b27172a0712072b571a5b0a5a051a1b7b2a6a672a072712072b57210b2a672a671a57120a6b772b5a1b5ba75)) = box30328_24_gram362_run0 := by decide +kernel

private def box30328_24_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram362_run0.bind (run row30328Orientation.signs 9 0xb0a7b075a075b052b2715071a05171b07210))).map Grid.toRows)
private def box30328_24_gram362_run32 : Option (Grid 12) := box30328_24_gram362_run32Rows.map Grid.ofRows
private theorem box30328_24_gram362_run32_eq : (box30328_24_gram362_run0.bind (run row30328Orientation.signs 9 0xb0a7b075a075b052b2715071a05171b07210)) = box30328_24_gram362_run32 := by decide +kernel

private theorem box30328_24_gram362_run : box30328_24_gram358_right.bind (run row30328Orientation.signs 41 0xb0a7b075a075b052b2715071a05171b07210b1a571a5a175a172b052b0712170712072b5b275b27172a0712072b571a5b0a5a051a1b7b2a6a672a072712072b57210b2a672a671a57120a6b772b5a1b5ba75) = box30328_24_gram362_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xb0a7b075a075b052b2715071a05171b07210b1a571a5a175a172b052b0712170712072b5b275b27172a0712072b571a5b0a5a051a1b7b2a6a672a072712072b57210b2a672a671a57120a6b772b5a1b5ba75 box30328_24_gram362_run0_eq (box30328_24_gram362_run32_eq)

def box30328_24_gram362 : Tree 12 := .close 41 0xb0a7b075a075b052b2715071a05171b07210b1a571a5a175a172b052b0712170712072b5b275b27172a0712072b571a5b0a5a051a1b7b2a6a672a072712072b57210b2a672a671a57120a6b772b5a1b5ba75
private theorem box30328_24_gram362_checked : box30328_24_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram358_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram362_run (by decide +kernel)

def box30328_24_gram358 : Tree 12 := .split 0 0x0 5 7 (-146494155052863) box30328_24_gram359 box30328_24_gram362
private theorem box30328_24_gram358_checked : box30328_24_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram354_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram358_run box30328_24_gram358_left_eq box30328_24_gram358_right_eq box30328_24_gram359_checked box30328_24_gram362_checked

def box30328_24_gram354 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (49315370295797) box30328_24_gram355 box30328_24_gram358
theorem box30328_24_gram354_checked : box30328_24_gram354.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram353_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram354_run box30328_24_gram354_left_eq box30328_24_gram354_right_eq box30328_24_gram355_checked box30328_24_gram358_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
