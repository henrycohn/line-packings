module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram379_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_25_gram380_run0 : Option (Grid 12) := box30328_25_gram380_run0Rows.map Grid.ofRows
private theorem box30328_25_gram380_run0_eq : (box30328_25_gram379_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_25_gram380_run0 := by decide +kernel

private theorem box30328_25_gram380_run : box30328_25_gram379_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_25_gram380_run0 :=
  box30328_25_gram380_run0_eq

private def box30328_25_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram380_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram380_left : Option (Grid 12) := box30328_25_gram380_leftRows.map Grid.ofRows
private theorem box30328_25_gram380_left_eq : splitChild? row30328Orientation.signs box30328_25_gram380_run0 0 0 0 7 (49816930048273) false = box30328_25_gram380_left := by decide +kernel

private def box30328_25_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram380_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram380_right : Option (Grid 12) := box30328_25_gram380_rightRows.map Grid.ofRows
private theorem box30328_25_gram380_right_eq : splitChild? row30328Orientation.signs box30328_25_gram380_run0 0 0 0 7 (49816930048273) true = box30328_25_gram380_right := by decide +kernel

private def box30328_25_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram380_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_25_gram381_run0 : Option (Grid 12) := box30328_25_gram381_run0Rows.map Grid.ofRows
private theorem box30328_25_gram381_run0_eq : (box30328_25_gram380_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_25_gram381_run0 := by decide +kernel

private theorem box30328_25_gram381_run : box30328_25_gram380_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_25_gram381_run0 :=
  box30328_25_gram381_run0_eq

private def box30328_25_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram381_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram381_left : Option (Grid 12) := box30328_25_gram381_leftRows.map Grid.ofRows
private theorem box30328_25_gram381_left_eq : splitChild? row30328Orientation.signs box30328_25_gram381_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram381_left := by decide +kernel

private def box30328_25_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram381_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram381_right : Option (Grid 12) := box30328_25_gram381_rightRows.map Grid.ofRows
private theorem box30328_25_gram381_right_eq : splitChild? row30328Orientation.signs box30328_25_gram381_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram381_right := by decide +kernel

private def box30328_25_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram381_left.bind (run row30328Orientation.signs 19 0x705171b0b17071a5a172b052b271b0712170721071a5b0a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram382_run0 : Option (Grid 12) := box30328_25_gram382_run0Rows.map Grid.ofRows
private theorem box30328_25_gram382_run0_eq : (box30328_25_gram381_left.bind (run row30328Orientation.signs 19 0x705171b0b17071a5a172b052b271b0712170721071a5b0a5a1727120721072b5b2a571a5ba75)) = box30328_25_gram382_run0 := by decide +kernel

private theorem box30328_25_gram382_run : box30328_25_gram381_left.bind (run row30328Orientation.signs 19 0x705171b0b17071a5a172b052b271b0712170721071a5b0a5a1727120721072b5b2a571a5ba75) = box30328_25_gram382_run0 :=
  box30328_25_gram382_run0_eq

def box30328_25_gram382 : Tree 12 := .close 19 0x705171b0b17071a5a172b052b271b0712170721071a5b0a5a1727120721072b5b2a571a5ba75
private theorem box30328_25_gram382_checked : box30328_25_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram382_run (by decide +kernel)

private def box30328_25_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram381_right.bind (run row30328Orientation.signs 12 0x7150712072b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_25_gram383_run0 : Option (Grid 12) := box30328_25_gram383_run0Rows.map Grid.ofRows
private theorem box30328_25_gram383_run0_eq : (box30328_25_gram381_right.bind (run row30328Orientation.signs 12 0x7150712072b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_25_gram383_run0 := by decide +kernel

private theorem box30328_25_gram383_run : box30328_25_gram381_right.bind (run row30328Orientation.signs 12 0x7150712072b571a5a172b2717120721072b5b2a571a5ba75) = box30328_25_gram383_run0 :=
  box30328_25_gram383_run0_eq

def box30328_25_gram383 : Tree 12 := .close 12 0x7150712072b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_25_gram383_checked : box30328_25_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram381_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram383_run (by decide +kernel)

def box30328_25_gram381 : Tree 12 := .split 2 0x72a07120 5 7 (-147067109458813) box30328_25_gram382 box30328_25_gram383
private theorem box30328_25_gram381_checked : box30328_25_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram380_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram381_run box30328_25_gram381_left_eq box30328_25_gram381_right_eq box30328_25_gram382_checked box30328_25_gram383_checked

private theorem box30328_25_gram384_run : box30328_25_gram380_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram380_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram380_right

private def box30328_25_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram380_right 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram384_left : Option (Grid 12) := box30328_25_gram384_leftRows.map Grid.ofRows
private theorem box30328_25_gram384_left_eq : splitChild? row30328Orientation.signs box30328_25_gram380_right 0 0 5 7 (-147067109458813) false = box30328_25_gram384_left := by decide +kernel

private def box30328_25_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram380_right 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram384_right : Option (Grid 12) := box30328_25_gram384_rightRows.map Grid.ofRows
private theorem box30328_25_gram384_right_eq : splitChild? row30328Orientation.signs box30328_25_gram380_right 0 0 5 7 (-147067109458813) true = box30328_25_gram384_right := by decide +kernel

private def box30328_25_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram384_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram385_run0 : Option (Grid 12) := box30328_25_gram385_run0Rows.map Grid.ofRows
private theorem box30328_25_gram385_run0_eq : (box30328_25_gram384_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_25_gram385_run0 := by decide +kernel

private theorem box30328_25_gram385_run : box30328_25_gram384_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_25_gram385_run0 :=
  box30328_25_gram385_run0_eq

private def box30328_25_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram385_run0 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram385_left : Option (Grid 12) := box30328_25_gram385_leftRows.map Grid.ofRows
private theorem box30328_25_gram385_left_eq : splitChild? row30328Orientation.signs box30328_25_gram385_run0 0 0 0 5 (174567631382846) false = box30328_25_gram385_left := by decide +kernel

private def box30328_25_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram385_run0 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram385_right : Option (Grid 12) := box30328_25_gram385_rightRows.map Grid.ofRows
private theorem box30328_25_gram385_right_eq : splitChild? row30328Orientation.signs box30328_25_gram385_run0 0 0 0 5 (174567631382846) true = box30328_25_gram385_right := by decide +kernel

private def box30328_25_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram385_left.bind (run row30328Orientation.signs 32 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370b170b310531097a692a6a2b570b5a672a37261723172a0726072b052b271b071a0513270b170317021707120721072b571a5a175a172b052b271712072102150))).map Grid.toRows)
private def box30328_25_gram386_run0 : Option (Grid 12) := box30328_25_gram386_run0Rows.map Grid.ofRows
private theorem box30328_25_gram386_run0_eq : (box30328_25_gram385_left.bind (run row30328Orientation.signs 32 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370b170b310531097a692a6a2b570b5a672a37261723172a0726072b052b271b071a0513270b170317021707120721072b571a5a175a172b052b271712072102150)) = box30328_25_gram386_run0 := by decide +kernel

private def box30328_25_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram386_run0.bind (run row30328Orientation.signs 27 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370))).map Grid.toRows)
private def box30328_25_gram386_run32 : Option (Grid 12) := box30328_25_gram386_run32Rows.map Grid.ofRows
private theorem box30328_25_gram386_run32_eq : (box30328_25_gram386_run0.bind (run row30328Orientation.signs 27 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370)) = box30328_25_gram386_run32 := by decide +kernel

private theorem box30328_25_gram386_run : box30328_25_gram385_left.bind (run row30328Orientation.signs 59 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370b170b310531097a692a6a2b570b5a672a37261723172a0726072b052b271b071a0513270b170317021707120721072b571a5a175a172b052b271712072102150) = box30328_25_gram386_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370b170b310531097a692a6a2b570b5a672a37261723172a0726072b052b271b071a0513270b170317021707120721072b571a5a175a172b052b271712072102150 box30328_25_gram386_run0_eq (box30328_25_gram386_run32_eq)

def box30328_25_gram386 : Tree 12 := .close 59 0x634131606450613064a961a963b843b831b786536572637253729172607286b154a1a4514051a6b076b0a1b071b072a032a0ba70b370b170b310531097a692a6a2b570b5a672a37261723172a0726072b052b271b071a0513270b170317021707120721072b571a5a175a172b052b271712072102150
private theorem box30328_25_gram386_checked : box30328_25_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram385_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram386_run (by decide +kernel)

private def box30328_25_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram385_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a5876565726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_25_gram387_run0 : Option (Grid 12) := box30328_25_gram387_run0Rows.map Grid.ofRows
private theorem box30328_25_gram387_run0_eq : (box30328_25_gram385_right.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a5876565726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150)) = box30328_25_gram387_run0 := by decide +kernel

private def box30328_25_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram387_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a587656572))).map Grid.toRows)
private def box30328_25_gram387_run32 : Option (Grid 12) := box30328_25_gram387_run32Rows.map Grid.ofRows
private theorem box30328_25_gram387_run32_eq : (box30328_25_gram387_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a587656572)) = box30328_25_gram387_run32 := by decide +kernel

private def box30328_25_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram387_run32.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_25_gram387_run64 : Option (Grid 12) := box30328_25_gram387_run64Rows.map Grid.ofRows
private theorem box30328_25_gram387_run64_eq : (box30328_25_gram387_run32.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051)) = box30328_25_gram387_run64 := by decide +kernel

private def box30328_25_gram387_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram387_run64.bind (run row30328Orientation.signs 21 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a853))).map Grid.toRows)
private def box30328_25_gram387_run96 : Option (Grid 12) := box30328_25_gram387_run96Rows.map Grid.ofRows
private theorem box30328_25_gram387_run96_eq : (box30328_25_gram387_run64.bind (run row30328Orientation.signs 21 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a853)) = box30328_25_gram387_run96 := by decide +kernel

private theorem box30328_25_gram387_run : box30328_25_gram385_right.bind (run row30328Orientation.signs 117 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a5876565726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150) = box30328_25_gram387_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a5876565726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150 box30328_25_gram387_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a587656572 box30328_25_gram387_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051 box30328_25_gram387_run64_eq (box30328_25_gram387_run96_eq)))

def box30328_25_gram387 : Tree 12 := .close 117 0x9184987291728172873271b097a082a072a032a0a8b781b782b680b692a6a2b5b1a5876586738073a85390a26572a372a072b052b271a051a6b0a1b071b072a032a0ba706370531063b831b792a6a2b5b1a587658673a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a6706370b31063b831b7a2b5b1a5a17587658673a372a0726072b052b271b071a05165b0a1b071b072a06370b310a2b5b1a571a5876565726372a1723172a0726072b052b271b071a051a1b03270317065207120721072b5a0b571a5a1726072b052b271b071a0517120721072b571a5b0a5a1b2b2a12150
private theorem box30328_25_gram387_checked : box30328_25_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram385_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram387_run (by decide +kernel)

def box30328_25_gram385 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (174567631382846) box30328_25_gram386 box30328_25_gram387
private theorem box30328_25_gram385_checked : box30328_25_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram384_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram385_run box30328_25_gram385_left_eq box30328_25_gram385_right_eq box30328_25_gram386_checked box30328_25_gram387_checked

private def box30328_25_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram384_right.bind (run row30328Orientation.signs 32 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0ba702170a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b02170a0b772b5b052b271b0717210b0a771a5a051a1b771a5712072b5b2a6a6b7ba75))).map Grid.toRows)
private def box30328_25_gram388_run0 : Option (Grid 12) := box30328_25_gram388_run0Rows.map Grid.ofRows
private theorem box30328_25_gram388_run0_eq : (box30328_25_gram384_right.bind (run row30328Orientation.signs 32 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0ba702170a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b02170a0b772b5b052b271b0717210b0a771a5a051a1b771a5712072b5b2a6a6b7ba75)) = box30328_25_gram388_run0 := by decide +kernel

private def box30328_25_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram388_run0.bind (run row30328Orientation.signs 17 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0))).map Grid.toRows)
private def box30328_25_gram388_run32 : Option (Grid 12) := box30328_25_gram388_run32Rows.map Grid.ofRows
private theorem box30328_25_gram388_run32_eq : (box30328_25_gram388_run0.bind (run row30328Orientation.signs 17 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0)) = box30328_25_gram388_run32 := by decide +kernel

private theorem box30328_25_gram388_run : box30328_25_gram384_right.bind (run row30328Orientation.signs 49 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0ba702170a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b02170a0b772b5b052b271b0717210b0a771a5a051a1b771a5712072b5b2a6a6b7ba75) = box30328_25_gram388_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0ba702170a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b02170a0b772b5b052b271b0717210b0a771a5a051a1b771a5712072b5b2a6a6b7ba75 box30328_25_gram388_run0_eq (box30328_25_gram388_run32_eq)

def box30328_25_gram388 : Tree 12 := .close 49 0x70a5a075a0725071705175b071b072a0a2b5a072b052b271b071a051705171b072a0ba702170a0b7b0a7a2b572b5b1a571a5b275a175b052b271a051a1b071b02170a0b772b5b052b271b0717210b0a771a5a051a1b771a5712072b5b2a6a6b7ba75
private theorem box30328_25_gram388_checked : box30328_25_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram384_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram388_run (by decide +kernel)

def box30328_25_gram384 : Tree 12 := .split 0 0x0 5 7 (-147067109458813) box30328_25_gram385 box30328_25_gram388
private theorem box30328_25_gram384_checked : box30328_25_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram380_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram384_run box30328_25_gram384_left_eq box30328_25_gram384_right_eq box30328_25_gram385_checked box30328_25_gram388_checked

def box30328_25_gram380 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (49816930048273) box30328_25_gram381 box30328_25_gram384
theorem box30328_25_gram380_checked : box30328_25_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram380_run box30328_25_gram380_left_eq box30328_25_gram380_right_eq box30328_25_gram381_checked box30328_25_gram384_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
