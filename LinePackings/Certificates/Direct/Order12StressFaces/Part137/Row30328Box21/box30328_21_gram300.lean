module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram299_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_21_gram300_run0 : Option (Grid 12) := box30328_21_gram300_run0Rows.map Grid.ofRows
private theorem box30328_21_gram300_run0_eq : (box30328_21_gram299_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_21_gram300_run0 := by decide +kernel

private theorem box30328_21_gram300_run : box30328_21_gram299_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_21_gram300_run0 :=
  box30328_21_gram300_run0_eq

private def box30328_21_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram300_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram300_left : Option (Grid 12) := box30328_21_gram300_leftRows.map Grid.ofRows
private theorem box30328_21_gram300_left_eq : splitChild? row30328Orientation.signs box30328_21_gram300_run0 0 0 0 7 (47813236682661) false = box30328_21_gram300_left := by decide +kernel

private def box30328_21_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram300_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram300_right : Option (Grid 12) := box30328_21_gram300_rightRows.map Grid.ofRows
private theorem box30328_21_gram300_right_eq : splitChild? row30328Orientation.signs box30328_21_gram300_run0 0 0 0 7 (47813236682661) true = box30328_21_gram300_right := by decide +kernel

private def box30328_21_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram300_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_21_gram301_run0 : Option (Grid 12) := box30328_21_gram301_run0Rows.map Grid.ofRows
private theorem box30328_21_gram301_run0_eq : (box30328_21_gram300_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_21_gram301_run0 := by decide +kernel

private theorem box30328_21_gram301_run : box30328_21_gram300_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_21_gram301_run0 :=
  box30328_21_gram301_run0_eq

private def box30328_21_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram301_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram301_left : Option (Grid 12) := box30328_21_gram301_leftRows.map Grid.ofRows
private theorem box30328_21_gram301_left_eq : splitChild? row30328Orientation.signs box30328_21_gram301_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram301_left := by decide +kernel

private def box30328_21_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram301_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram301_right : Option (Grid 12) := box30328_21_gram301_rightRows.map Grid.ofRows
private theorem box30328_21_gram301_right_eq : splitChild? row30328Orientation.signs box30328_21_gram301_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram301_right := by decide +kernel

private def box30328_21_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram301_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram302_run0 : Option (Grid 12) := box30328_21_gram302_run0Rows.map Grid.ofRows
private theorem box30328_21_gram302_run0_eq : (box30328_21_gram301_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_21_gram302_run0 := by decide +kernel

private theorem box30328_21_gram302_run : box30328_21_gram301_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75) = box30328_21_gram302_run0 :=
  box30328_21_gram302_run0_eq

def box30328_21_gram302 : Tree 12 := .close 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_21_gram302_checked : box30328_21_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram302_run (by decide +kernel)

private def box30328_21_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram301_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram303_run0 : Option (Grid 12) := box30328_21_gram303_run0Rows.map Grid.ofRows
private theorem box30328_21_gram303_run0_eq : (box30328_21_gram301_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75)) = box30328_21_gram303_run0 := by decide +kernel

private theorem box30328_21_gram303_run : box30328_21_gram301_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75) = box30328_21_gram303_run0 :=
  box30328_21_gram303_run0_eq

def box30328_21_gram303 : Tree 12 := .close 7 0x50212170725072b5b2a571a5ba75
private theorem box30328_21_gram303_checked : box30328_21_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram303_run (by decide +kernel)

def box30328_21_gram301 : Tree 12 := .split 2 0x72a07120 5 7 (-144809477712410) box30328_21_gram302 box30328_21_gram303
private theorem box30328_21_gram301_checked : box30328_21_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram301_run box30328_21_gram301_left_eq box30328_21_gram301_right_eq box30328_21_gram302_checked box30328_21_gram303_checked

private theorem box30328_21_gram304_run : box30328_21_gram300_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram300_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram300_right

private def box30328_21_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram300_right 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram304_left : Option (Grid 12) := box30328_21_gram304_leftRows.map Grid.ofRows
private theorem box30328_21_gram304_left_eq : splitChild? row30328Orientation.signs box30328_21_gram300_right 0 0 5 7 (-144809477712410) false = box30328_21_gram304_left := by decide +kernel

private def box30328_21_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram300_right 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram304_right : Option (Grid 12) := box30328_21_gram304_rightRows.map Grid.ofRows
private theorem box30328_21_gram304_right_eq : splitChild? row30328Orientation.signs box30328_21_gram300_right 0 0 5 7 (-144809477712410) true = box30328_21_gram304_right := by decide +kernel

private def box30328_21_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram304_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a172b271a051721071a5a1726120721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram305_run0 : Option (Grid 12) := box30328_21_gram305_run0Rows.map Grid.ofRows
private theorem box30328_21_gram305_run0_eq : (box30328_21_gram304_left.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a172b271a051721071a5a1726120721071a5712072b5a1b5b2a5ba75)) = box30328_21_gram305_run0 := by decide +kernel

private def box30328_21_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram305_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271))).map Grid.toRows)
private def box30328_21_gram305_run32 : Option (Grid 12) := box30328_21_gram305_run32Rows.map Grid.ofRows
private theorem box30328_21_gram305_run32_eq : (box30328_21_gram305_run0.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271)) = box30328_21_gram305_run32 := by decide +kernel

private def box30328_21_gram305_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram305_run32.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70))).map Grid.toRows)
private def box30328_21_gram305_run64 : Option (Grid 12) := box30328_21_gram305_run64Rows.map Grid.ofRows
private theorem box30328_21_gram305_run64_eq : (box30328_21_gram305_run32.bind (run row30328Orientation.signs 32 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70)) = box30328_21_gram305_run64 := by decide +kernel

private def box30328_21_gram305_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram305_run64.bind (run row30328Orientation.signs 3 0x918498729172))).map Grid.toRows)
private def box30328_21_gram305_run96 : Option (Grid 12) := box30328_21_gram305_run96Rows.map Grid.ofRows
private theorem box30328_21_gram305_run96_eq : (box30328_21_gram305_run64.bind (run row30328Orientation.signs 3 0x918498729172)) = box30328_21_gram305_run96 := by decide +kernel

private theorem box30328_21_gram305_run : box30328_21_gram304_left.bind (run row30328Orientation.signs 99 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a172b271a051721071a5a1726120721071a5712072b5a1b5b2a5ba75) = box30328_21_gram305_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a172b271a051721071a5a1726120721071a5712072b5a1b5b2a5ba75 box30328_21_gram305_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271 box30328_21_gram305_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70 box30328_21_gram305_run64_eq (box30328_21_gram305_run96_eq)))

def box30328_21_gram305 : Tree 12 := .close 99 0x9184987291728172873271b097a082a072a032a0a270a830873082b680b692a6a87587658673807390a270a26572a372a0726072b052b271b071a051a6b0a1b072a032a0ba70a370637092a6a2b5b1a58765a67265726372a172a0726072b0526571b271b071a051a1b071b072a0a2703270b17061702170721072b571a5a0726072b052b271b071a051a1b071b0721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a172b271a051721071a5a1726120721071a5712072b5a1b5b2a5ba75
private theorem box30328_21_gram305_checked : box30328_21_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram304_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram305_run (by decide +kernel)

private def box30328_21_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram304_right.bind (run row30328Orientation.signs 23 0x50212170725072b571a5a172b271712072b5b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram306_run0 : Option (Grid 12) := box30328_21_gram306_run0Rows.map Grid.ofRows
private theorem box30328_21_gram306_run0_eq : (box30328_21_gram304_right.bind (run row30328Orientation.signs 23 0x50212170725072b571a5a172b271712072b5b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a571a5ba75)) = box30328_21_gram306_run0 := by decide +kernel

private theorem box30328_21_gram306_run : box30328_21_gram304_right.bind (run row30328Orientation.signs 23 0x50212170725072b571a5a172b271712072b5b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a571a5ba75) = box30328_21_gram306_run0 :=
  box30328_21_gram306_run0_eq

def box30328_21_gram306 : Tree 12 := .close 23 0x50212170725072b571a5a172b271712072b5b2717120721072b571a5a1b7b2a672a07120a6b772b5b2a571a5ba75
private theorem box30328_21_gram306_checked : box30328_21_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram306_run (by decide +kernel)

def box30328_21_gram304 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram305 box30328_21_gram306
private theorem box30328_21_gram304_checked : box30328_21_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram304_run box30328_21_gram304_left_eq box30328_21_gram304_right_eq box30328_21_gram305_checked box30328_21_gram306_checked

def box30328_21_gram300 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (47813236682661) box30328_21_gram301 box30328_21_gram304
theorem box30328_21_gram300_checked : box30328_21_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram300_run box30328_21_gram300_left_eq box30328_21_gram300_right_eq box30328_21_gram301_checked box30328_21_gram304_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
