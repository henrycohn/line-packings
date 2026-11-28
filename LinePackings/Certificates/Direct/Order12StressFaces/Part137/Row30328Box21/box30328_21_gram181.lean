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
private def box30328_21_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram167_right.bind (run row30328Orientation.signs 2 0x61522150))).map Grid.toRows)
private def box30328_21_gram181_run0 : Option (Grid 12) := box30328_21_gram181_run0Rows.map Grid.ofRows
private theorem box30328_21_gram181_run0_eq : (box30328_21_gram167_right.bind (run row30328Orientation.signs 2 0x61522150)) = box30328_21_gram181_run0 := by decide +kernel

private theorem box30328_21_gram181_run : box30328_21_gram167_right.bind (run row30328Orientation.signs 2 0x61522150) = box30328_21_gram181_run0 :=
  box30328_21_gram181_run0_eq

private def box30328_21_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram181_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram181_left : Option (Grid 12) := box30328_21_gram181_leftRows.map Grid.ofRows
private theorem box30328_21_gram181_left_eq : splitChild? row30328Orientation.signs box30328_21_gram181_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram181_left := by decide +kernel

private def box30328_21_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram181_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram181_right : Option (Grid 12) := box30328_21_gram181_rightRows.map Grid.ofRows
private theorem box30328_21_gram181_right_eq : splitChild? row30328Orientation.signs box30328_21_gram181_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram181_right := by decide +kernel

private def box30328_21_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram181_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram182_run0 : Option (Grid 12) := box30328_21_gram182_run0Rows.map Grid.ofRows
private theorem box30328_21_gram182_run0_eq : (box30328_21_gram181_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_21_gram182_run0 := by decide +kernel

private theorem box30328_21_gram182_run : box30328_21_gram181_left.bind (run row30328Orientation.signs 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_21_gram182_run0 :=
  box30328_21_gram182_run0_eq

private def box30328_21_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram182_run0 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram182_left : Option (Grid 12) := box30328_21_gram182_leftRows.map Grid.ofRows
private theorem box30328_21_gram182_left_eq : splitChild? row30328Orientation.signs box30328_21_gram182_run0 0 0 0 5 (150695091889019) false = box30328_21_gram182_left := by decide +kernel

private def box30328_21_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram182_run0 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram182_right : Option (Grid 12) := box30328_21_gram182_rightRows.map Grid.ofRows
private theorem box30328_21_gram182_right_eq : splitChild? row30328Orientation.signs box30328_21_gram182_run0 0 0 0 5 (150695091889019) true = box30328_21_gram182_right := by decide +kernel

private def box30328_21_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram182_left.bind (run row30328Orientation.signs 9 0x6372a1b0b3a032a0a370a0b5b052a0512150))).map Grid.toRows)
private def box30328_21_gram183_run0 : Option (Grid 12) := box30328_21_gram183_run0Rows.map Grid.ofRows
private theorem box30328_21_gram183_run0_eq : (box30328_21_gram182_left.bind (run row30328Orientation.signs 9 0x6372a1b0b3a032a0a370a0b5b052a0512150)) = box30328_21_gram183_run0 := by decide +kernel

private theorem box30328_21_gram183_run : box30328_21_gram182_left.bind (run row30328Orientation.signs 9 0x6372a1b0b3a032a0a370a0b5b052a0512150) = box30328_21_gram183_run0 :=
  box30328_21_gram183_run0_eq

private def box30328_21_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram183_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram183_left : Option (Grid 12) := box30328_21_gram183_leftRows.map Grid.ofRows
private theorem box30328_21_gram183_left_eq : splitChild? row30328Orientation.signs box30328_21_gram183_run0 0 0 0 7 (82107188418114) false = box30328_21_gram183_left := by decide +kernel

private def box30328_21_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram183_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram183_right : Option (Grid 12) := box30328_21_gram183_rightRows.map Grid.ofRows
private theorem box30328_21_gram183_right_eq : splitChild? row30328Orientation.signs box30328_21_gram183_run0 0 0 0 7 (82107188418114) true = box30328_21_gram183_right := by decide +kernel

private def box30328_21_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram183_left.bind (run row30328Orientation.signs 32 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653a2538253a672a372607272a063b8867382738753a253a37263725310321053b7a6b065b0a1b071b065a072a0b3706370317031b7a0b5b0a5607271b072a0ba70))).map Grid.toRows)
private def box30328_21_gram184_run0 : Option (Grid 12) := box30328_21_gram184_run0Rows.map Grid.ofRows
private theorem box30328_21_gram184_run0_eq : (box30328_21_gram183_left.bind (run row30328Orientation.signs 32 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653a2538253a672a372607272a063b8867382738753a253a37263725310321053b7a6b065b0a1b071b065a072a0b3706370317031b7a0b5b0a5607271b072a0ba70)) = box30328_21_gram184_run0 := by decide +kernel

private def box30328_21_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram184_run0.bind (run row30328Orientation.signs 32 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653))).map Grid.toRows)
private def box30328_21_gram184_run32 : Option (Grid 12) := box30328_21_gram184_run32Rows.map Grid.ofRows
private theorem box30328_21_gram184_run32_eq : (box30328_21_gram184_run0.bind (run row30328Orientation.signs 32 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653)) = box30328_21_gram184_run32 := by decide +kernel

private def box30328_21_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram184_run32.bind (run row30328Orientation.signs 3 0x918498729172))).map Grid.toRows)
private def box30328_21_gram184_run64 : Option (Grid 12) := box30328_21_gram184_run64Rows.map Grid.ofRows
private theorem box30328_21_gram184_run64_eq : (box30328_21_gram184_run32.bind (run row30328Orientation.signs 3 0x918498729172)) = box30328_21_gram184_run64 := by decide +kernel

private theorem box30328_21_gram184_run : box30328_21_gram183_left.bind (run row30328Orientation.signs 67 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653a2538253a672a372607272a063b8867382738753a253a37263725310321053b7a6b065b0a1b071b065a072a0b3706370317031b7a0b5b0a5607271b072a0ba70) = box30328_21_gram184_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653a2538253a672a372607272a063b8867382738753a253a37263725310321053b7a6b065b0a1b071b065a072a0b3706370317031b7a0b5b0a5607271b072a0ba70 box30328_21_gram184_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653 box30328_21_gram184_run32_eq (box30328_21_gram184_run64_eq))

def box30328_21_gram184 : Tree 12 := .close 67 0x918498729172927197617261984187b097a08730813061a99184807390a2987291726172805287b097a072a08730813082b692a6865390a280526532a6b063b882b692a68653a2538253a672a372607272a063b8867382738753a253a37263725310321053b7a6b065b0a1b071b065a072a0b3706370317031b7a0b5b0a5607271b072a0ba70
private theorem box30328_21_gram184_checked : box30328_21_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram183_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram184_run (by decide +kernel)

private def box30328_21_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram183_right.bind (run row30328Orientation.signs 3 0x315053b7b370))).map Grid.toRows)
private def box30328_21_gram185_run0 : Option (Grid 12) := box30328_21_gram185_run0Rows.map Grid.ofRows
private theorem box30328_21_gram185_run0_eq : (box30328_21_gram183_right.bind (run row30328Orientation.signs 3 0x315053b7b370)) = box30328_21_gram185_run0 := by decide +kernel

private theorem box30328_21_gram185_run : box30328_21_gram183_right.bind (run row30328Orientation.signs 3 0x315053b7b370) = box30328_21_gram185_run0 :=
  box30328_21_gram185_run0_eq

private def box30328_21_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram185_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram185_left : Option (Grid 12) := box30328_21_gram185_leftRows.map Grid.ofRows
private theorem box30328_21_gram185_left_eq : splitChild? row30328Orientation.signs box30328_21_gram185_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram185_left := by decide +kernel

private def box30328_21_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram185_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram185_right : Option (Grid 12) := box30328_21_gram185_rightRows.map Grid.ofRows
private theorem box30328_21_gram185_right_eq : splitChild? row30328Orientation.signs box30328_21_gram185_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram185_right := by decide +kernel

private def box30328_21_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram185_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram186_run0 : Option (Grid 12) := box30328_21_gram186_run0Rows.map Grid.ofRows
private theorem box30328_21_gram186_run0_eq : (box30328_21_gram185_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram186_run0 := by decide +kernel

private theorem box30328_21_gram186_run : box30328_21_gram185_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram186_run0 :=
  box30328_21_gram186_run0_eq

def box30328_21_gram186 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram186_checked : box30328_21_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram186_run (by decide +kernel)

private def box30328_21_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram185_right.bind (run row30328Orientation.signs 32 0x80b6b08680736073867287626052873263b882b665838653825363a26372a6b065b082305310321086ba8073a853875365b265726072b2a072a0a370317053b731b772b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram187_run0 : Option (Grid 12) := box30328_21_gram187_run0Rows.map Grid.ofRows
private theorem box30328_21_gram187_run0_eq : (box30328_21_gram185_right.bind (run row30328Orientation.signs 32 0x80b6b08680736073867287626052873263b882b665838653825363a26372a6b065b082305310321086ba8073a853875365b265726072b2a072a0a370317053b731b772b5a0b571a5b0a5ba75)) = box30328_21_gram187_run0 := by decide +kernel

private def box30328_21_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram187_run0.bind (run row30328Orientation.signs 6 0x80b6b0868073607386728762))).map Grid.toRows)
private def box30328_21_gram187_run32 : Option (Grid 12) := box30328_21_gram187_run32Rows.map Grid.ofRows
private theorem box30328_21_gram187_run32_eq : (box30328_21_gram187_run0.bind (run row30328Orientation.signs 6 0x80b6b0868073607386728762)) = box30328_21_gram187_run32 := by decide +kernel

private theorem box30328_21_gram187_run : box30328_21_gram185_right.bind (run row30328Orientation.signs 38 0x80b6b08680736073867287626052873263b882b665838653825363a26372a6b065b082305310321086ba8073a853875365b265726072b2a072a0a370317053b731b772b5a0b571a5b0a5ba75) = box30328_21_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x80b6b08680736073867287626052873263b882b665838653825363a26372a6b065b082305310321086ba8073a853875365b265726072b2a072a0a370317053b731b772b5a0b571a5b0a5ba75 box30328_21_gram187_run0_eq (box30328_21_gram187_run32_eq)

def box30328_21_gram187 : Tree 12 := .close 38 0x80b6b08680736073867287626052873263b882b665838653825363a26372a6b065b082305310321086ba8073a853875365b265726072b2a072a0a370317053b731b772b5a0b571a5b0a5ba75
private theorem box30328_21_gram187_checked : box30328_21_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram187_run (by decide +kernel)

def box30328_21_gram185 : Tree 12 := .split 3 0x315053b7b370 5 7 (-197344644714380) box30328_21_gram186 box30328_21_gram187
private theorem box30328_21_gram185_checked : box30328_21_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram183_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram185_run box30328_21_gram185_left_eq box30328_21_gram185_right_eq box30328_21_gram186_checked box30328_21_gram187_checked

def box30328_21_gram183 : Tree 12 := .split 9 0x6372a1b0b3a032a0a370a0b5b052a0512150 0 7 (82107188418114) box30328_21_gram184 box30328_21_gram185
private theorem box30328_21_gram183_checked : box30328_21_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram182_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram183_run box30328_21_gram183_left_eq box30328_21_gram183_right_eq box30328_21_gram184_checked box30328_21_gram185_checked

private def box30328_21_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram182_right.bind (run row30328Orientation.signs 16 0xb0a56372b052a051a1b0b3a0b2a032a0a3704210a0b5b0a5b052a05140512150))).map Grid.toRows)
private def box30328_21_gram188_run0 : Option (Grid 12) := box30328_21_gram188_run0Rows.map Grid.ofRows
private theorem box30328_21_gram188_run0_eq : (box30328_21_gram182_right.bind (run row30328Orientation.signs 16 0xb0a56372b052a051a1b0b3a0b2a032a0a3704210a0b5b0a5b052a05140512150)) = box30328_21_gram188_run0 := by decide +kernel

private theorem box30328_21_gram188_run : box30328_21_gram182_right.bind (run row30328Orientation.signs 16 0xb0a56372b052a051a1b0b3a0b2a032a0a3704210a0b5b0a5b052a05140512150) = box30328_21_gram188_run0 :=
  box30328_21_gram188_run0_eq

private def box30328_21_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram188_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram188_left : Option (Grid 12) := box30328_21_gram188_leftRows.map Grid.ofRows
private theorem box30328_21_gram188_left_eq : splitChild? row30328Orientation.signs box30328_21_gram188_run0 0 0 0 7 (82107188418114) false = box30328_21_gram188_left := by decide +kernel

private def box30328_21_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram188_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram188_right : Option (Grid 12) := box30328_21_gram188_rightRows.map Grid.ofRows
private theorem box30328_21_gram188_right_eq : splitChild? row30328Orientation.signs box30328_21_gram188_run0 0 0 0 7 (82107188418114) true = box30328_21_gram188_right := by decide +kernel

private def box30328_21_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram188_left.bind (run row30328Orientation.signs 32 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b052805287326532a051a1b0b2a072a063b882b6a0b58653a2538253823063b886738073875365b065a053103210a6b063703170312043b853b7607271b072a032a0b370a370))).map Grid.toRows)
private def box30328_21_gram189_run0 : Option (Grid 12) := box30328_21_gram189_run0Rows.map Grid.ofRows
private theorem box30328_21_gram189_run0_eq : (box30328_21_gram188_left.bind (run row30328Orientation.signs 32 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b052805287326532a051a1b0b2a072a063b882b6a0b58653a2538253823063b886738073875365b065a053103210a6b063703170312043b853b7607271b072a032a0b370a370)) = box30328_21_gram189_run0 := by decide +kernel

private def box30328_21_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram189_run0.bind (run row30328Orientation.signs 32 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b05280528732))).map Grid.toRows)
private def box30328_21_gram189_run32 : Option (Grid 12) := box30328_21_gram189_run32Rows.map Grid.ofRows
private theorem box30328_21_gram189_run32_eq : (box30328_21_gram189_run0.bind (run row30328Orientation.signs 32 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b05280528732)) = box30328_21_gram189_run32 := by decide +kernel

private def box30328_21_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram189_run32.bind (run row30328Orientation.signs 10 0x42a3426364326471427174614361634174b061b0))).map Grid.toRows)
private def box30328_21_gram189_run64 : Option (Grid 12) := box30328_21_gram189_run64Rows.map Grid.ofRows
private theorem box30328_21_gram189_run64_eq : (box30328_21_gram189_run32.bind (run row30328Orientation.signs 10 0x42a3426364326471427174614361634174b061b0)) = box30328_21_gram189_run64 := by decide +kernel

private theorem box30328_21_gram189_run : box30328_21_gram188_left.bind (run row30328Orientation.signs 74 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b052805287326532a051a1b0b2a072a063b882b6a0b58653a2538253823063b886738073875365b065a053103210a6b063703170312043b853b7607271b072a032a0b370a370) = box30328_21_gram189_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b052805287326532a051a1b0b2a072a063b882b6a0b58653a2538253823063b886738073875365b065a053103210a6b063703170312043b853b7607271b072a032a0b370a370 box30328_21_gram189_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b05280528732 box30328_21_gram189_run32_eq (box30328_21_gram189_run64_eq))

def box30328_21_gram189 : Tree 12 := .close 74 0x42a3426364326471427174614361634174b061b074804380637064a9807360736172b0528052408187b0a6b0b2a072a0a480a870a85031508730813063b882b6a0b5b0a574838653a253a3726072b052805287326532a051a1b0b2a072a063b882b6a0b58653a2538253823063b886738073875365b065a053103210a6b063703170312043b853b7607271b072a032a0b370a370
private theorem box30328_21_gram189_checked : box30328_21_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram188_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram189_run (by decide +kernel)

private def box30328_21_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram188_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram190_run0 : Option (Grid 12) := box30328_21_gram190_run0Rows.map Grid.ofRows
private theorem box30328_21_gram190_run0_eq : (box30328_21_gram188_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram190_run0 := by decide +kernel

private theorem box30328_21_gram190_run : box30328_21_gram188_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram190_run0 :=
  box30328_21_gram190_run0_eq

def box30328_21_gram190 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram190_checked : box30328_21_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram188_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram190_run (by decide +kernel)

def box30328_21_gram188 : Tree 12 := .split 16 0xb0a56372b052a051a1b0b3a0b2a032a0a3704210a0b5b0a5b052a05140512150 0 7 (82107188418114) box30328_21_gram189 box30328_21_gram190
private theorem box30328_21_gram188_checked : box30328_21_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram182_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram188_run box30328_21_gram188_left_eq box30328_21_gram188_right_eq box30328_21_gram189_checked box30328_21_gram190_checked

def box30328_21_gram182 : Tree 12 := .split 12 0x72b571a5a1b0b2a0a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (150695091889019) box30328_21_gram183 box30328_21_gram188
private theorem box30328_21_gram182_checked : box30328_21_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram182_run box30328_21_gram182_left_eq box30328_21_gram182_right_eq box30328_21_gram183_checked box30328_21_gram188_checked

private def box30328_21_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram181_right.bind (run row30328Orientation.signs 32 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052b271b071a051a1b071b072a03270712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram191_run0 : Option (Grid 12) := box30328_21_gram191_run0Rows.map Grid.ofRows
private theorem box30328_21_gram191_run0_eq : (box30328_21_gram181_right.bind (run row30328Orientation.signs 32 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052b271b071a051a1b071b072a03270712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_21_gram191_run0 := by decide +kernel

private def box30328_21_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram191_run0.bind (run row30328Orientation.signs 32 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052))).map Grid.toRows)
private def box30328_21_gram191_run32 : Option (Grid 12) := box30328_21_gram191_run32Rows.map Grid.ofRows
private theorem box30328_21_gram191_run32_eq : (box30328_21_gram191_run0.bind (run row30328Orientation.signs 32 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052)) = box30328_21_gram191_run32 := by decide +kernel

private def box30328_21_gram191_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram191_run32.bind (run row30328Orientation.signs 9 0xa8b7875353b7b370b3a05310a37232a03170))).map Grid.toRows)
private def box30328_21_gram191_run64 : Option (Grid 12) := box30328_21_gram191_run64Rows.map Grid.ofRows
private theorem box30328_21_gram191_run64_eq : (box30328_21_gram191_run32.bind (run row30328Orientation.signs 9 0xa8b7875353b7b370b3a05310a37232a03170)) = box30328_21_gram191_run64 := by decide +kernel

private theorem box30328_21_gram191_run : box30328_21_gram181_right.bind (run row30328Orientation.signs 73 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052b271b071a051a1b071b072a03270712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_21_gram191_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052b271b071a051a1b071b072a03270712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_21_gram191_run0_eq (run_from_eq row30328Orientation.signs 32 9 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052 box30328_21_gram191_run32_eq (box30328_21_gram191_run64_eq))

private def box30328_21_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram191_run64 0 0 0 5 (150695091889019) false).map Grid.toRows)
private def box30328_21_gram191_left : Option (Grid 12) := box30328_21_gram191_leftRows.map Grid.ofRows
private theorem box30328_21_gram191_left_eq : splitChild? row30328Orientation.signs box30328_21_gram191_run64 0 0 0 5 (150695091889019) false = box30328_21_gram191_left := by decide +kernel

private def box30328_21_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram191_run64 0 0 0 5 (150695091889019) true).map Grid.toRows)
private def box30328_21_gram191_right : Option (Grid 12) := box30328_21_gram191_rightRows.map Grid.ofRows
private theorem box30328_21_gram191_right_eq : splitChild? row30328Orientation.signs box30328_21_gram191_run64 0 0 0 5 (150695091889019) true = box30328_21_gram191_right := by decide +kernel

private def box30328_21_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram191_left.bind (run row30328Orientation.signs 15 0x86b1531031b792a66172a07265b071b065a072a0b3706072b052a0512150))).map Grid.toRows)
private def box30328_21_gram192_run0 : Option (Grid 12) := box30328_21_gram192_run0Rows.map Grid.ofRows
private theorem box30328_21_gram192_run0_eq : (box30328_21_gram191_left.bind (run row30328Orientation.signs 15 0x86b1531031b792a66172a07265b071b065a072a0b3706072b052a0512150)) = box30328_21_gram192_run0 := by decide +kernel

private theorem box30328_21_gram192_run : box30328_21_gram191_left.bind (run row30328Orientation.signs 15 0x86b1531031b792a66172a07265b071b065a072a0b3706072b052a0512150) = box30328_21_gram192_run0 :=
  box30328_21_gram192_run0_eq

private def box30328_21_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram192_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram192_left : Option (Grid 12) := box30328_21_gram192_leftRows.map Grid.ofRows
private theorem box30328_21_gram192_left_eq : splitChild? row30328Orientation.signs box30328_21_gram192_run0 0 0 0 7 (82107188418114) false = box30328_21_gram192_left := by decide +kernel

private def box30328_21_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram192_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram192_right : Option (Grid 12) := box30328_21_gram192_rightRows.map Grid.ofRows
private theorem box30328_21_gram192_right_eq : splitChild? row30328Orientation.signs box30328_21_gram192_run0 0 0 0 7 (82107188418114) true = box30328_21_gram192_right := by decide +kernel

private def box30328_21_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram192_left.bind (run row30328Orientation.signs 29 0x918498729172873287b097a072a08130321031b782b680b692a6865390a2a67265726372a0726072b271a6b071b072a032a0ba70a270b1703170))).map Grid.toRows)
private def box30328_21_gram193_run0 : Option (Grid 12) := box30328_21_gram193_run0Rows.map Grid.ofRows
private theorem box30328_21_gram193_run0_eq : (box30328_21_gram192_left.bind (run row30328Orientation.signs 29 0x918498729172873287b097a072a08130321031b782b680b692a6865390a2a67265726372a0726072b271a6b071b072a032a0ba70a270b1703170)) = box30328_21_gram193_run0 := by decide +kernel

private theorem box30328_21_gram193_run : box30328_21_gram192_left.bind (run row30328Orientation.signs 29 0x918498729172873287b097a072a08130321031b782b680b692a6865390a2a67265726372a0726072b271a6b071b072a032a0ba70a270b1703170) = box30328_21_gram193_run0 :=
  box30328_21_gram193_run0_eq

def box30328_21_gram193 : Tree 12 := .close 29 0x918498729172873287b097a072a08130321031b782b680b692a6865390a2a67265726372a0726072b271a6b071b072a032a0ba70a270b1703170
private theorem box30328_21_gram193_checked : box30328_21_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram193_run (by decide +kernel)

private def box30328_21_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram192_right.bind (run row30328Orientation.signs 21 0x80738762805282b686538253657272a063b8867382738753a25363725310321053b731b787b3b3703170))).map Grid.toRows)
private def box30328_21_gram194_run0 : Option (Grid 12) := box30328_21_gram194_run0Rows.map Grid.ofRows
private theorem box30328_21_gram194_run0_eq : (box30328_21_gram192_right.bind (run row30328Orientation.signs 21 0x80738762805282b686538253657272a063b8867382738753a25363725310321053b731b787b3b3703170)) = box30328_21_gram194_run0 := by decide +kernel

private theorem box30328_21_gram194_run : box30328_21_gram192_right.bind (run row30328Orientation.signs 21 0x80738762805282b686538253657272a063b8867382738753a25363725310321053b731b787b3b3703170) = box30328_21_gram194_run0 :=
  box30328_21_gram194_run0_eq

def box30328_21_gram194 : Tree 12 := .close 21 0x80738762805282b686538253657272a063b8867382738753a25363725310321053b731b787b3b3703170
private theorem box30328_21_gram194_checked : box30328_21_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram194_run (by decide +kernel)

def box30328_21_gram192 : Tree 12 := .split 15 0x86b1531031b792a66172a07265b071b065a072a0b3706072b052a0512150 0 7 (82107188418114) box30328_21_gram193 box30328_21_gram194
private theorem box30328_21_gram192_checked : box30328_21_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram191_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram192_run box30328_21_gram192_left_eq box30328_21_gram192_right_eq box30328_21_gram193_checked box30328_21_gram194_checked

private def box30328_21_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram191_right.bind (run row30328Orientation.signs 32 0xb052b271b071a05163b853b792a680738753a672a172a0726072a6b071b086a072a0b37053b7a853a672a372a0726072b052b271b071a05171b072a0b370321031b780738753a172a072b052b271a05121505310))).map Grid.toRows)
private def box30328_21_gram195_run0 : Option (Grid 12) := box30328_21_gram195_run0Rows.map Grid.ofRows
private theorem box30328_21_gram195_run0_eq : (box30328_21_gram191_right.bind (run row30328Orientation.signs 32 0xb052b271b071a05163b853b792a680738753a672a172a0726072a6b071b086a072a0b37053b7a853a672a372a0726072b052b271b071a05171b072a0b370321031b780738753a172a072b052b271a05121505310)) = box30328_21_gram195_run0 := by decide +kernel

private def box30328_21_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram195_run0.bind (run row30328Orientation.signs 10 0xb052b271b071a05163b853b792a680738753a672))).map Grid.toRows)
private def box30328_21_gram195_run32 : Option (Grid 12) := box30328_21_gram195_run32Rows.map Grid.ofRows
private theorem box30328_21_gram195_run32_eq : (box30328_21_gram195_run0.bind (run row30328Orientation.signs 10 0xb052b271b071a05163b853b792a680738753a672)) = box30328_21_gram195_run32 := by decide +kernel

private theorem box30328_21_gram195_run : box30328_21_gram191_right.bind (run row30328Orientation.signs 42 0xb052b271b071a05163b853b792a680738753a672a172a0726072a6b071b086a072a0b37053b7a853a672a372a0726072b052b271b071a05171b072a0b370321031b780738753a172a072b052b271a05121505310) = box30328_21_gram195_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0xb052b271b071a05163b853b792a680738753a672a172a0726072a6b071b086a072a0b37053b7a853a672a372a0726072b052b271b071a05171b072a0b370321031b780738753a172a072b052b271a05121505310 box30328_21_gram195_run0_eq (box30328_21_gram195_run32_eq)

private def box30328_21_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram195_run32 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram195_left : Option (Grid 12) := box30328_21_gram195_leftRows.map Grid.ofRows
private theorem box30328_21_gram195_left_eq : splitChild? row30328Orientation.signs box30328_21_gram195_run32 0 0 0 7 (82107188418114) false = box30328_21_gram195_left := by decide +kernel

private def box30328_21_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram195_run32 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram195_right : Option (Grid 12) := box30328_21_gram195_rightRows.map Grid.ofRows
private theorem box30328_21_gram195_right_eq : splitChild? row30328Orientation.signs box30328_21_gram195_run32 0 0 0 7 (82107188418114) true = box30328_21_gram195_right := by decide +kernel

private def box30328_21_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram195_left.bind (run row30328Orientation.signs 32 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b3105310321063b831b782b680b692a6a853865390a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670b3706370a270b1703170))).map Grid.toRows)
private def box30328_21_gram196_run0 : Option (Grid 12) := box30328_21_gram196_run0Rows.map Grid.ofRows
private theorem box30328_21_gram196_run0_eq : (box30328_21_gram195_left.bind (run row30328Orientation.signs 32 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b3105310321063b831b782b680b692a6a853865390a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670b3706370a270b1703170)) = box30328_21_gram196_run0 := by decide +kernel

private def box30328_21_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram196_run0.bind (run row30328Orientation.signs 31 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b310))).map Grid.toRows)
private def box30328_21_gram196_run32 : Option (Grid 12) := box30328_21_gram196_run32Rows.map Grid.ofRows
private theorem box30328_21_gram196_run32_eq : (box30328_21_gram196_run0.bind (run row30328Orientation.signs 31 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b310)) = box30328_21_gram196_run32 := by decide +kernel

private theorem box30328_21_gram196_run : box30328_21_gram195_left.bind (run row30328Orientation.signs 63 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b3105310321063b831b782b680b692a6a853865390a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670b3706370a270b1703170) = box30328_21_gram196_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b3105310321063b831b782b680b692a6a853865390a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670b3706370a270b1703170 box30328_21_gram196_run0_eq (box30328_21_gram196_run32_eq)

def box30328_21_gram196 : Tree 12 := .close 63 0x632132a0316061a963b891848653a2539872a672a372637291726172607287326532a05187b0a6b076b0a1b071b097a082a072a0ba70a270b1708130b3105310321063b831b782b680b692a6a853865390a2a6726572a372a0726072b052b271b071a051a6b0a1b071b065a072a032a0ba70a670b3706370a270b1703170
private theorem box30328_21_gram196_checked : box30328_21_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram196_run (by decide +kernel)

private def box30328_21_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram195_right.bind (run row30328Orientation.signs 19 0x807387628052853282b686538253653282a082305310321063b853b7867365a0b37063703170))).map Grid.toRows)
private def box30328_21_gram197_run0 : Option (Grid 12) := box30328_21_gram197_run0Rows.map Grid.ofRows
private theorem box30328_21_gram197_run0_eq : (box30328_21_gram195_right.bind (run row30328Orientation.signs 19 0x807387628052853282b686538253653282a082305310321063b853b7867365a0b37063703170)) = box30328_21_gram197_run0 := by decide +kernel

private theorem box30328_21_gram197_run : box30328_21_gram195_right.bind (run row30328Orientation.signs 19 0x807387628052853282b686538253653282a082305310321063b853b7867365a0b37063703170) = box30328_21_gram197_run0 :=
  box30328_21_gram197_run0_eq

def box30328_21_gram197 : Tree 12 := .close 19 0x807387628052853282b686538253653282a082305310321063b853b7867365a0b37063703170
private theorem box30328_21_gram197_checked : box30328_21_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram197_run (by decide +kernel)

def box30328_21_gram195 : Tree 12 := .split 42 0xb052b271b071a05163b853b792a680738753a672a172a0726072a6b071b086a072a0b37053b7a853a672a372a0726072b052b271b071a05171b072a0b370321031b780738753a172a072b052b271a05121505310 0 7 (82107188418114) box30328_21_gram196 box30328_21_gram197
private theorem box30328_21_gram195_checked : box30328_21_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram191_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram195_run box30328_21_gram195_left_eq box30328_21_gram195_right_eq box30328_21_gram196_checked box30328_21_gram197_checked

def box30328_21_gram191 : Tree 12 := .split 73 0xa8b7875353b7b370b3a05310a37232a0317031b7a37271b0b3a072a032a0a372a072b052b071a051a1b071b0b2a072a032a0a372a072b052b271b071a051a1b071b072a032a072b571a5a3726372a072b052b271b071a051a1b071b072a03270712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a051a1b0b2a072a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (150695091889019) box30328_21_gram192 box30328_21_gram195
private theorem box30328_21_gram191_checked : box30328_21_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram191_run box30328_21_gram191_left_eq box30328_21_gram191_right_eq box30328_21_gram192_checked box30328_21_gram195_checked

def box30328_21_gram181 : Tree 12 := .split 2 0x61522150 5 7 (-186837611313986) box30328_21_gram182 box30328_21_gram191
theorem box30328_21_gram181_checked : box30328_21_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram167_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram181_run box30328_21_gram181_left_eq box30328_21_gram181_right_eq box30328_21_gram182_checked box30328_21_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
