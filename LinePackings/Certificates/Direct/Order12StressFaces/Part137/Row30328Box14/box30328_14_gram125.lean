module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram124_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_14_gram125_run0 : Option (Grid 12) := box30328_14_gram125_run0Rows.map Grid.ofRows
private theorem box30328_14_gram125_run0_eq : (box30328_14_gram124_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_14_gram125_run0 := by decide +kernel

private theorem box30328_14_gram125_run : box30328_14_gram124_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_14_gram125_run0 :=
  box30328_14_gram125_run0_eq

private def box30328_14_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram125_left : Option (Grid 12) := box30328_14_gram125_leftRows.map Grid.ofRows
private theorem box30328_14_gram125_left_eq : splitChild? row30328Orientation.signs box30328_14_gram125_run0 0 0 0 7 (90676120585678) false = box30328_14_gram125_left := by decide +kernel

private def box30328_14_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram125_right : Option (Grid 12) := box30328_14_gram125_rightRows.map Grid.ofRows
private theorem box30328_14_gram125_right_eq : splitChild? row30328Orientation.signs box30328_14_gram125_run0 0 0 0 7 (90676120585678) true = box30328_14_gram125_right := by decide +kernel

private theorem box30328_14_gram126_run : box30328_14_gram125_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram125_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram125_left

private def box30328_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_left 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram126_left : Option (Grid 12) := box30328_14_gram126_leftRows.map Grid.ofRows
private theorem box30328_14_gram126_left_eq : splitChild? row30328Orientation.signs box30328_14_gram125_left 0 0 5 7 (-184730199710416) false = box30328_14_gram126_left := by decide +kernel

private def box30328_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_left 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram126_right : Option (Grid 12) := box30328_14_gram126_rightRows.map Grid.ofRows
private theorem box30328_14_gram126_right_eq : splitChild? row30328Orientation.signs box30328_14_gram125_left 0 0 5 7 (-184730199710416) true = box30328_14_gram126_right := by decide +kernel

private def box30328_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram126_left.bind (run row30328Orientation.signs 32 0xa372321043b853b74296b370317031b792a6a8b565a2a672a0726072b071a6b071b0b3a072a0ba70a0726072b071a05171b0a37072b571a5a172a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram127_run0 : Option (Grid 12) := box30328_14_gram127_run0Rows.map Grid.ofRows
private theorem box30328_14_gram127_run0_eq : (box30328_14_gram126_left.bind (run row30328Orientation.signs 32 0xa372321043b853b74296b370317031b792a6a8b565a2a672a0726072b071a6b071b0b3a072a0ba70a0726072b071a05171b0a37072b571a5a172a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_14_gram127_run0 := by decide +kernel

private def box30328_14_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram127_run0.bind (run row30328Orientation.signs 13 0xa372321043b853b74296b370317031b792a6a8b565a2a672a072))).map Grid.toRows)
private def box30328_14_gram127_run32 : Option (Grid 12) := box30328_14_gram127_run32Rows.map Grid.ofRows
private theorem box30328_14_gram127_run32_eq : (box30328_14_gram127_run0.bind (run row30328Orientation.signs 13 0xa372321043b853b74296b370317031b792a6a8b565a2a672a072)) = box30328_14_gram127_run32 := by decide +kernel

private theorem box30328_14_gram127_run : box30328_14_gram126_left.bind (run row30328Orientation.signs 45 0xa372321043b853b74296b370317031b792a6a8b565a2a672a0726072b071a6b071b0b3a072a0ba70a0726072b071a05171b0a37072b571a5a172a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_14_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa372321043b853b74296b370317031b792a6a8b565a2a672a0726072b071a6b071b0b3a072a0ba70a0726072b071a05171b0a37072b571a5a172a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_14_gram127_run0_eq (box30328_14_gram127_run32_eq)

private def box30328_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram127_run32 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram127_left : Option (Grid 12) := box30328_14_gram127_leftRows.map Grid.ofRows
private theorem box30328_14_gram127_left_eq : splitChild? row30328Orientation.signs box30328_14_gram127_run32 0 0 0 5 (125440880142127) false = box30328_14_gram127_left := by decide +kernel

private def box30328_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram127_run32 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram127_right : Option (Grid 12) := box30328_14_gram127_rightRows.map Grid.ofRows
private theorem box30328_14_gram127_right_eq : splitChild? row30328Orientation.signs box30328_14_gram127_run32 0 0 0 5 (125440880142127) true = box30328_14_gram127_right := by decide +kernel

private def box30328_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram127_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b065b0b2a072a0a150b4107410421086ba64a992a6a853a253a672a372a07260726052a432b0714031a6b065b071b072a0ba705320312042103210b052a0512150))).map Grid.toRows)
private def box30328_14_gram128_run0 : Option (Grid 12) := box30328_14_gram128_run0Rows.map Grid.ofRows
private theorem box30328_14_gram128_run0_eq : (box30328_14_gram127_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b065b0b2a072a0a150b4107410421086ba64a992a6a853a253a672a372a07260726052a432b0714031a6b065b071b072a0ba705320312042103210b052a0512150)) = box30328_14_gram128_run0 := by decide +kernel

private def box30328_14_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram128_run0.bind (run row30328Orientation.signs 32 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b0))).map Grid.toRows)
private def box30328_14_gram128_run32 : Option (Grid 12) := box30328_14_gram128_run32Rows.map Grid.ofRows
private theorem box30328_14_gram128_run32_eq : (box30328_14_gram128_run0.bind (run row30328Orientation.signs 32 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b0)) = box30328_14_gram128_run32 := by decide +kernel

private def box30328_14_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram128_run32.bind (run row30328Orientation.signs 14 0x42a342634361643164a961a963b843b8b48691848653538298726372))).map Grid.toRows)
private def box30328_14_gram128_run64 : Option (Grid 12) := box30328_14_gram128_run64Rows.map Grid.ofRows
private theorem box30328_14_gram128_run64_eq : (box30328_14_gram128_run32.bind (run row30328Orientation.signs 14 0x42a342634361643164a961a963b843b8b48691848653538298726372)) = box30328_14_gram128_run64 := by decide +kernel

private theorem box30328_14_gram128_run : box30328_14_gram127_left.bind (run row30328Orientation.signs 78 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b065b0b2a072a0a150b4107410421086ba64a992a6a853a253a672a372a07260726052a432b0714031a6b065b071b072a0ba705320312042103210b052a0512150) = box30328_14_gram128_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b065b0b2a072a0a150b4107410421086ba64a992a6a853a253a672a372a07260726052a432b0714031a6b065b071b072a0ba705320312042103210b052a0512150 box30328_14_gram128_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b0 box30328_14_gram128_run32_eq (box30328_14_gram128_run64_eq))

def box30328_14_gram128 : Tree 12 := .close 78 0x42a342634361643164a961a963b843b8b4869184865353829872637291728172617287326532a4326431a6b071b097a0b3a072a064a963b843b882b692a64296876565838653a25390a2a672a37263726172a0726072a4324271a6b065b0b2a072a0a150b4107410421086ba64a992a6a853a253a672a372a07260726052a432b0714031a6b065b071b072a0ba705320312042103210b052a0512150
private theorem box30328_14_gram128_checked : box30328_14_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram128_run (by decide +kernel)

private def box30328_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram127_right.bind (run row30328Orientation.signs 32 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a2538287326532a6b063b882b692a686536532b271b07163b853b78653a672637263b886baa853a3726072a6b065b071b072a0ba70b370ba5032106172b052a0512150))).map Grid.toRows)
private def box30328_14_gram129_run0 : Option (Grid 12) := box30328_14_gram129_run0Rows.map Grid.ofRows
private theorem box30328_14_gram129_run0_eq : (box30328_14_gram127_right.bind (run row30328Orientation.signs 32 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a2538287326532a6b063b882b692a686536532b271b07163b853b78653a672637263b886baa853a3726072a6b065b071b072a0ba70b370ba5032106172b052a0512150)) = box30328_14_gram129_run0 := by decide +kernel

private def box30328_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram129_run0.bind (run row30328Orientation.signs 19 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a25382))).map Grid.toRows)
private def box30328_14_gram129_run32 : Option (Grid 12) := box30328_14_gram129_run32Rows.map Grid.ofRows
private theorem box30328_14_gram129_run32_eq : (box30328_14_gram129_run0.bind (run row30328Orientation.signs 19 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a25382)) = box30328_14_gram129_run32 := by decide +kernel

private theorem box30328_14_gram129_run : box30328_14_gram127_right.bind (run row30328Orientation.signs 51 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a2538287326532a6b063b882b692a686536532b271b07163b853b78653a672637263b886baa853a3726072a6b065b071b072a0ba70b370ba5032106172b052a0512150) = box30328_14_gram129_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a2538287326532a6b063b882b692a686536532b271b07163b853b78653a672637263b886baa853a3726072a6b065b071b072a0ba70b370ba5032106172b052a0512150 box30328_14_gram129_run0_eq (box30328_14_gram129_run32_eq)

def box30328_14_gram129 : Tree 12 := .close 51 0x6321316061a963b89184987286729172817260528732658792a6827687658653825397a2538287326532a6b063b882b692a686536532b271b07163b853b78653a672637263b886baa853a3726072a6b065b071b072a0ba70b370ba5032106172b052a0512150
private theorem box30328_14_gram129_checked : box30328_14_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram129_run (by decide +kernel)

def box30328_14_gram127 : Tree 12 := .split 45 0xa372321043b853b74296b370317031b792a6a8b565a2a672a0726072b071a6b071b0b3a072a0ba70a0726072b071a05171b0a37072b571a5a172a072b052b271a051a1b071b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (125440880142127) box30328_14_gram128 box30328_14_gram129
private theorem box30328_14_gram127_checked : box30328_14_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram127_run box30328_14_gram127_left_eq box30328_14_gram127_right_eq box30328_14_gram128_checked box30328_14_gram129_checked

private def box30328_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram126_right.bind (run row30328Orientation.signs 32 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270b170b31031b772b571a5a372a072b052b271b071a051a1b071b0b3a0a37032707210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_14_gram130_run0 : Option (Grid 12) := box30328_14_gram130_run0Rows.map Grid.ofRows
private theorem box30328_14_gram130_run0_eq : (box30328_14_gram126_right.bind (run row30328Orientation.signs 32 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270b170b31031b772b571a5a372a072b052b271b071a051a1b071b0b3a0a37032707210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75)) = box30328_14_gram130_run0 := by decide +kernel

private def box30328_14_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram130_run0.bind (run row30328Orientation.signs 24 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270))).map Grid.toRows)
private def box30328_14_gram130_run32 : Option (Grid 12) := box30328_14_gram130_run32Rows.map Grid.ofRows
private theorem box30328_14_gram130_run32_eq : (box30328_14_gram130_run0.bind (run row30328Orientation.signs 24 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270)) = box30328_14_gram130_run32 := by decide +kernel

private theorem box30328_14_gram130_run : box30328_14_gram126_right.bind (run row30328Orientation.signs 56 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270b170b31031b772b571a5a372a072b052b271b071a051a1b071b0b3a0a37032707210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75) = box30328_14_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270b170b31031b772b571a5a372a072b052b271b071a051a1b071b0b3a0a37032707210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75 box30328_14_gram130_run0_eq (box30328_14_gram130_run32_eq)

def box30328_14_gram130 : Tree 12 := .close 56 0xb26565838653637276b065b053a0b2a072a032a0a27053b772b5a372a0726072b07175b071b072a032a0ba70b370a270b170b31031b772b571a5a372a072b052b271b071a051a1b071b0b3a0a37032707210b0a772b571a5a172a072b052b271a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_14_gram130_checked : box30328_14_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram130_run (by decide +kernel)

def box30328_14_gram126 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram127 box30328_14_gram130
private theorem box30328_14_gram126_checked : box30328_14_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram126_run box30328_14_gram126_left_eq box30328_14_gram126_right_eq box30328_14_gram127_checked box30328_14_gram130_checked

private theorem box30328_14_gram131_run : box30328_14_gram125_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram125_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram125_right

private def box30328_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_right 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram131_left : Option (Grid 12) := box30328_14_gram131_leftRows.map Grid.ofRows
private theorem box30328_14_gram131_left_eq : splitChild? row30328Orientation.signs box30328_14_gram125_right 0 0 5 7 (-184730199710416) false = box30328_14_gram131_left := by decide +kernel

private def box30328_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram125_right 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram131_right : Option (Grid 12) := box30328_14_gram131_rightRows.map Grid.ofRows
private theorem box30328_14_gram131_right_eq : splitChild? row30328Orientation.signs box30328_14_gram125_right 0 0 5 7 (-184730199710416) true = box30328_14_gram131_right := by decide +kernel

private def box30328_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram131_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram132_run0 : Option (Grid 12) := box30328_14_gram132_run0Rows.map Grid.ofRows
private theorem box30328_14_gram132_run0_eq : (box30328_14_gram131_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_14_gram132_run0 := by decide +kernel

private theorem box30328_14_gram132_run : box30328_14_gram131_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_14_gram132_run0 :=
  box30328_14_gram132_run0_eq

private def box30328_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram132_run0 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram132_left : Option (Grid 12) := box30328_14_gram132_leftRows.map Grid.ofRows
private theorem box30328_14_gram132_left_eq : splitChild? row30328Orientation.signs box30328_14_gram132_run0 0 0 0 5 (125440880142127) false = box30328_14_gram132_left := by decide +kernel

private def box30328_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram132_run0 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram132_right : Option (Grid 12) := box30328_14_gram132_rightRows.map Grid.ofRows
private theorem box30328_14_gram132_right_eq : splitChild? row30328Orientation.signs box30328_14_gram132_run0 0 0 0 5 (125440880142127) true = box30328_14_gram132_right := by decide +kernel

private def box30328_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram132_left.bind (run row30328Orientation.signs 32 0x43b872b5b370b250b073b3a0a372321031b772b571a5a051a1b071b0b3a072a0a0b571a5b073b052a051a1b0b3a0b210b073a051b3a0a370a1203120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_14_gram133_run0 : Option (Grid 12) := box30328_14_gram133_run0Rows.map Grid.ofRows
private theorem box30328_14_gram133_run0_eq : (box30328_14_gram132_left.bind (run row30328Orientation.signs 32 0x43b872b5b370b250b073b3a0a372321031b772b571a5a051a1b071b0b3a072a0a0b571a5b073b052a051a1b0b3a0b210b073a051b3a0a370a1203120a0b5b0a5b052a0512150)) = box30328_14_gram133_run0 := by decide +kernel

private def box30328_14_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram133_run0.bind (run row30328Orientation.signs 3 0x43b872b5b370))).map Grid.toRows)
private def box30328_14_gram133_run32 : Option (Grid 12) := box30328_14_gram133_run32Rows.map Grid.ofRows
private theorem box30328_14_gram133_run32_eq : (box30328_14_gram133_run0.bind (run row30328Orientation.signs 3 0x43b872b5b370)) = box30328_14_gram133_run32 := by decide +kernel

private theorem box30328_14_gram133_run : box30328_14_gram132_left.bind (run row30328Orientation.signs 35 0x43b872b5b370b250b073b3a0a372321031b772b571a5a051a1b071b0b3a072a0a0b571a5b073b052a051a1b0b3a0b210b073a051b3a0a370a1203120a0b5b0a5b052a0512150) = box30328_14_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x43b872b5b370b250b073b3a0a372321031b772b571a5a051a1b071b0b3a072a0a0b571a5b073b052a051a1b0b3a0b210b073a051b3a0a370a1203120a0b5b0a5b052a0512150 box30328_14_gram133_run0_eq (box30328_14_gram133_run32_eq)

private def box30328_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram133_run32 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram133_left : Option (Grid 12) := box30328_14_gram133_leftRows.map Grid.ofRows
private theorem box30328_14_gram133_left_eq : splitChild? row30328Orientation.signs box30328_14_gram133_run32 0 0 0 7 (102264373771161) false = box30328_14_gram133_left := by decide +kernel

private def box30328_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram133_run32 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram133_right : Option (Grid 12) := box30328_14_gram133_rightRows.map Grid.ofRows
private theorem box30328_14_gram133_right_eq : splitChild? row30328Orientation.signs box30328_14_gram133_run32 0 0 0 7 (102264373771161) true = box30328_14_gram133_right := by decide +kernel

private def box30328_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram133_left.bind (run row30328Orientation.signs 19 0x7483a253a372a1724210321053b787b365b2607271b072a0b3703170b25031b7b073a07271b0))).map Grid.toRows)
private def box30328_14_gram134_run0 : Option (Grid 12) := box30328_14_gram134_run0Rows.map Grid.ofRows
private theorem box30328_14_gram134_run0_eq : (box30328_14_gram133_left.bind (run row30328Orientation.signs 19 0x7483a253a372a1724210321053b787b365b2607271b072a0b3703170b25031b7b073a07271b0)) = box30328_14_gram134_run0 := by decide +kernel

private theorem box30328_14_gram134_run : box30328_14_gram133_left.bind (run row30328Orientation.signs 19 0x7483a253a372a1724210321053b787b365b2607271b072a0b3703170b25031b7b073a07271b0) = box30328_14_gram134_run0 :=
  box30328_14_gram134_run0_eq

private def box30328_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram134_run0 0 0 5 7 (-195644426075463) false).map Grid.toRows)
private def box30328_14_gram134_left : Option (Grid 12) := box30328_14_gram134_leftRows.map Grid.ofRows
private theorem box30328_14_gram134_left_eq : splitChild? row30328Orientation.signs box30328_14_gram134_run0 0 0 5 7 (-195644426075463) false = box30328_14_gram134_left := by decide +kernel

private def box30328_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram134_run0 0 0 5 7 (-195644426075463) true).map Grid.toRows)
private def box30328_14_gram134_right : Option (Grid 12) := box30328_14_gram134_rightRows.map Grid.ofRows
private theorem box30328_14_gram134_right_eq : splitChild? row30328Orientation.signs box30328_14_gram134_run0 0 0 5 7 (-195644426075463) true = box30328_14_gram134_right := by decide +kernel

private def box30328_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram134_left.bind (run row30328Orientation.signs 32 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b5658380738653825397a2637287626052a432a6b065b0b2a0321063b882b692a686738753a253825363a2a672a3726372617260724271a6b03170823053b772b5a0b571a5ba758073))).map Grid.toRows)
private def box30328_14_gram135_run0 : Option (Grid 12) := box30328_14_gram135_run0Rows.map Grid.ofRows
private theorem box30328_14_gram135_run0_eq : (box30328_14_gram134_left.bind (run row30328Orientation.signs 32 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b5658380738653825397a2637287626052a432a6b065b0b2a0321063b882b692a686738753a253825363a2a672a3726372617260724271a6b03170823053b772b5a0b571a5ba758073)) = box30328_14_gram135_run0 := by decide +kernel

private def box30328_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram135_run0.bind (run row30328Orientation.signs 23 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b56583807386538253))).map Grid.toRows)
private def box30328_14_gram135_run32 : Option (Grid 12) := box30328_14_gram135_run32Rows.map Grid.ofRows
private theorem box30328_14_gram135_run32_eq : (box30328_14_gram135_run0.bind (run row30328Orientation.signs 23 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b56583807386538253)) = box30328_14_gram135_run32 := by decide +kernel

private theorem box30328_14_gram135_run : box30328_14_gram134_left.bind (run row30328Orientation.signs 55 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b5658380738653825397a2637287626052a432a6b065b0b2a0321063b882b692a686738753a253825363a2a672a3726372617260724271a6b03170823053b772b5a0b571a5ba758073) = box30328_14_gram135_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b5658380738653825397a2637287626052a432a6b065b0b2a0321063b882b692a686738753a253825363a2a672a3726372617260724271a6b03170823053b772b5a0b571a5ba758073 box30328_14_gram135_run0_eq (box30328_14_gram135_run32_eq)

def box30328_14_gram135 : Tree 12 := .close 55 0x6194918498729172876281526152873265328132643161b064a963b860b882b680b692a672b5658380738653825397a2637287626052a432a6b065b0b2a0321063b882b692a686738753a253825363a2a672a3726372617260724271a6b03170823053b772b5a0b571a5ba758073
private theorem box30328_14_gram135_checked : box30328_14_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram135_run (by decide +kernel)

private def box30328_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram134_right.bind (run row30328Orientation.signs 18 0x327676b572b56385b265658365325320321063b88673875363723170721053b772b571a5))).map Grid.toRows)
private def box30328_14_gram136_run0 : Option (Grid 12) := box30328_14_gram136_run0Rows.map Grid.ofRows
private theorem box30328_14_gram136_run0_eq : (box30328_14_gram134_right.bind (run row30328Orientation.signs 18 0x327676b572b56385b265658365325320321063b88673875363723170721053b772b571a5)) = box30328_14_gram136_run0 := by decide +kernel

private theorem box30328_14_gram136_run : box30328_14_gram134_right.bind (run row30328Orientation.signs 18 0x327676b572b56385b265658365325320321063b88673875363723170721053b772b571a5) = box30328_14_gram136_run0 :=
  box30328_14_gram136_run0_eq

def box30328_14_gram136 : Tree 12 := .close 18 0x327676b572b56385b265658365325320321063b88673875363723170721053b772b571a5
private theorem box30328_14_gram136_checked : box30328_14_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram134_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram136_run (by decide +kernel)

def box30328_14_gram134 : Tree 12 := .split 19 0x7483a253a372a1724210321053b787b365b2607271b072a0b3703170b25031b7b073a07271b0 5 7 (-195644426075463) box30328_14_gram135 box30328_14_gram136
private theorem box30328_14_gram134_checked : box30328_14_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram134_run box30328_14_gram134_left_eq box30328_14_gram134_right_eq box30328_14_gram135_checked box30328_14_gram136_checked

private def box30328_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram133_right.bind (run row30328Orientation.signs 32 0x2065658360738563538263707620652063b8827660737263865382538732653232a063b882b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a07260727230))).map Grid.toRows)
private def box30328_14_gram137_run0 : Option (Grid 12) := box30328_14_gram137_run0Rows.map Grid.ofRows
private theorem box30328_14_gram137_run0_eq : (box30328_14_gram133_right.bind (run row30328Orientation.signs 32 0x2065658360738563538263707620652063b8827660737263865382538732653232a063b882b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a07260727230)) = box30328_14_gram137_run0 := by decide +kernel

private def box30328_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram137_run0.bind (run row30328Orientation.signs 12 0x2065658360738563538263707620652063b8827660737263))).map Grid.toRows)
private def box30328_14_gram137_run32 : Option (Grid 12) := box30328_14_gram137_run32Rows.map Grid.ofRows
private theorem box30328_14_gram137_run32_eq : (box30328_14_gram137_run0.bind (run row30328Orientation.signs 12 0x2065658360738563538263707620652063b8827660737263)) = box30328_14_gram137_run32 := by decide +kernel

private theorem box30328_14_gram137_run : box30328_14_gram133_right.bind (run row30328Orientation.signs 44 0x2065658360738563538263707620652063b8827660737263865382538732653232a063b882b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a07260727230) = box30328_14_gram137_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x2065658360738563538263707620652063b8827660737263865382538732653232a063b882b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a07260727230 box30328_14_gram137_run0_eq (box30328_14_gram137_run32_eq)

def box30328_14_gram137 : Tree 12 := .close 44 0x2065658360738563538263707620652063b8827660737263865382538732653232a063b882b68653a37265b032a0637063b8a372a072607232a0865053b772b5605265b0b370b250b07380736572a3726372a07260727230
private theorem box30328_14_gram137_checked : box30328_14_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram137_run (by decide +kernel)

def box30328_14_gram133 : Tree 12 := .split 35 0x43b872b5b370b250b073b3a0a372321031b772b571a5a051a1b071b0b3a072a0a0b571a5b073b052a051a1b0b3a0b210b073a051b3a0a370a1203120a0b5b0a5b052a0512150 0 7 (102264373771161) box30328_14_gram134 box30328_14_gram137
private theorem box30328_14_gram133_checked : box30328_14_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram133_run box30328_14_gram133_left_eq box30328_14_gram133_right_eq box30328_14_gram134_checked box30328_14_gram137_checked

private def box30328_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram132_right.bind (run row30328Orientation.signs 14 0xb3a0a37072b571a5b052a051a1203120b210a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_14_gram138_run0 : Option (Grid 12) := box30328_14_gram138_run0Rows.map Grid.ofRows
private theorem box30328_14_gram138_run0_eq : (box30328_14_gram132_right.bind (run row30328Orientation.signs 14 0xb3a0a37072b571a5b052a051a1203120b210a0b5b0a5b052a0512150)) = box30328_14_gram138_run0 := by decide +kernel

private theorem box30328_14_gram138_run : box30328_14_gram132_right.bind (run row30328Orientation.signs 14 0xb3a0a37072b571a5b052a051a1203120b210a0b5b0a5b052a0512150) = box30328_14_gram138_run0 :=
  box30328_14_gram138_run0_eq

private def box30328_14_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram138_run0 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram138_left : Option (Grid 12) := box30328_14_gram138_leftRows.map Grid.ofRows
private theorem box30328_14_gram138_left_eq : splitChild? row30328Orientation.signs box30328_14_gram138_run0 0 0 0 7 (102264373771161) false = box30328_14_gram138_left := by decide +kernel

private def box30328_14_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram138_run0 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram138_right : Option (Grid 12) := box30328_14_gram138_rightRows.map Grid.ofRows
private theorem box30328_14_gram138_right_eq : splitChild? row30328Orientation.signs box30328_14_gram138_run0 0 0 0 7 (102264373771161) true = box30328_14_gram138_right := by decide +kernel

private def box30328_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram138_left.bind (run row30328Orientation.signs 8 0x3210a8b787b3b370317031b7b07371b0))).map Grid.toRows)
private def box30328_14_gram139_run0 : Option (Grid 12) := box30328_14_gram139_run0Rows.map Grid.ofRows
private theorem box30328_14_gram139_run0_eq : (box30328_14_gram138_left.bind (run row30328Orientation.signs 8 0x3210a8b787b3b370317031b7b07371b0)) = box30328_14_gram139_run0 := by decide +kernel

private theorem box30328_14_gram139_run : box30328_14_gram138_left.bind (run row30328Orientation.signs 8 0x3210a8b787b3b370317031b7b07371b0) = box30328_14_gram139_run0 :=
  box30328_14_gram139_run0_eq

private def box30328_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram139_run0 0 0 5 7 (-195644426075463) false).map Grid.toRows)
private def box30328_14_gram139_left : Option (Grid 12) := box30328_14_gram139_leftRows.map Grid.ofRows
private theorem box30328_14_gram139_left_eq : splitChild? row30328Orientation.signs box30328_14_gram139_run0 0 0 5 7 (-195644426075463) false = box30328_14_gram139_left := by decide +kernel

private def box30328_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram139_run0 0 0 5 7 (-195644426075463) true).map Grid.toRows)
private def box30328_14_gram139_right : Option (Grid 12) := box30328_14_gram139_rightRows.map Grid.ofRows
private theorem box30328_14_gram139_right_eq : splitChild? row30328Orientation.signs box30328_14_gram139_run0 0 0 5 7 (-195644426075463) true = box30328_14_gram139_right := by decide +kernel

private def box30328_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram139_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873282b692a672b58653825397a2a6b065b086a0b2a092a671a58073a8538753a25365a2a672a37263726072a6b0a1b053b772b5a0b5b0a5ba75827387536072b27153707250))).map Grid.toRows)
private def box30328_14_gram140_run0 : Option (Grid 12) := box30328_14_gram140_run0Rows.map Grid.ofRows
private theorem box30328_14_gram140_run0_eq : (box30328_14_gram139_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261728762873282b692a672b58653825397a2a6b065b086a0b2a092a671a58073a8538753a25365a2a672a37263726072a6b0a1b053b772b5a0b5b0a5ba75827387536072b27153707250)) = box30328_14_gram140_run0 := by decide +kernel

private def box30328_14_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram140_run0.bind (run row30328Orientation.signs 10 0x61a9918498729172817261728762873282b692a6))).map Grid.toRows)
private def box30328_14_gram140_run32 : Option (Grid 12) := box30328_14_gram140_run32Rows.map Grid.ofRows
private theorem box30328_14_gram140_run32_eq : (box30328_14_gram140_run0.bind (run row30328Orientation.signs 10 0x61a9918498729172817261728762873282b692a6)) = box30328_14_gram140_run32 := by decide +kernel

private theorem box30328_14_gram140_run : box30328_14_gram139_left.bind (run row30328Orientation.signs 42 0x61a9918498729172817261728762873282b692a672b58653825397a2a6b065b086a0b2a092a671a58073a8538753a25365a2a672a37263726072a6b0a1b053b772b5a0b5b0a5ba75827387536072b27153707250) = box30328_14_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x61a9918498729172817261728762873282b692a672b58653825397a2a6b065b086a0b2a092a671a58073a8538753a25365a2a672a37263726072a6b0a1b053b772b5a0b5b0a5ba75827387536072b27153707250 box30328_14_gram140_run0_eq (box30328_14_gram140_run32_eq)

def box30328_14_gram140 : Tree 12 := .close 42 0x61a9918498729172817261728762873282b692a672b58653825397a2a6b065b086a0b2a092a671a58073a8538753a25365a2a672a37263726072a6b0a1b053b772b5a0b5b0a5ba75827387536072b27153707250
private theorem box30328_14_gram140_checked : box30328_14_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram140_run (by decide +kernel)

private def box30328_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram139_right.bind (run row30328Orientation.signs 26 0x76536382538285628652653263b882b665838653825363726532321063b8867382738753637272a0317053b772b5a0b571a5ba75))).map Grid.toRows)
private def box30328_14_gram141_run0 : Option (Grid 12) := box30328_14_gram141_run0Rows.map Grid.ofRows
private theorem box30328_14_gram141_run0_eq : (box30328_14_gram139_right.bind (run row30328Orientation.signs 26 0x76536382538285628652653263b882b665838653825363726532321063b8867382738753637272a0317053b772b5a0b571a5ba75)) = box30328_14_gram141_run0 := by decide +kernel

private theorem box30328_14_gram141_run : box30328_14_gram139_right.bind (run row30328Orientation.signs 26 0x76536382538285628652653263b882b665838653825363726532321063b8867382738753637272a0317053b772b5a0b571a5ba75) = box30328_14_gram141_run0 :=
  box30328_14_gram141_run0_eq

def box30328_14_gram141 : Tree 12 := .close 26 0x76536382538285628652653263b882b665838653825363726532321063b8867382738753637272a0317053b772b5a0b571a5ba75
private theorem box30328_14_gram141_checked : box30328_14_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram141_run (by decide +kernel)

def box30328_14_gram139 : Tree 12 := .split 8 0x3210a8b787b3b370317031b7b07371b0 5 7 (-195644426075463) box30328_14_gram140 box30328_14_gram141
private theorem box30328_14_gram139_checked : box30328_14_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram138_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram139_run box30328_14_gram139_left_eq box30328_14_gram139_right_eq box30328_14_gram140_checked box30328_14_gram141_checked

private def box30328_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram138_right.bind (run row30328Orientation.signs 10 0x65b065a0a6b0a1b0b073a0726072b37072507230))).map Grid.toRows)
private def box30328_14_gram142_run0 : Option (Grid 12) := box30328_14_gram142_run0Rows.map Grid.ofRows
private theorem box30328_14_gram142_run0_eq : (box30328_14_gram138_right.bind (run row30328Orientation.signs 10 0x65b065a0a6b0a1b0b073a0726072b37072507230)) = box30328_14_gram142_run0 := by decide +kernel

private theorem box30328_14_gram142_run : box30328_14_gram138_right.bind (run row30328Orientation.signs 10 0x65b065a0a6b0a1b0b073a0726072b37072507230) = box30328_14_gram142_run0 :=
  box30328_14_gram142_run0_eq

private def box30328_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram142_run0 0 0 5 7 (-195644426075463) false).map Grid.toRows)
private def box30328_14_gram142_left : Option (Grid 12) := box30328_14_gram142_leftRows.map Grid.ofRows
private theorem box30328_14_gram142_left_eq : splitChild? row30328Orientation.signs box30328_14_gram142_run0 0 0 5 7 (-195644426075463) false = box30328_14_gram142_left := by decide +kernel

private def box30328_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram142_run0 0 0 5 7 (-195644426075463) true).map Grid.toRows)
private def box30328_14_gram142_right : Option (Grid 12) := box30328_14_gram142_rightRows.map Grid.ofRows
private theorem box30328_14_gram142_right_eq : splitChild? row30328Orientation.signs box30328_14_gram142_run0 0 0 5 7 (-195644426075463) true = box30328_14_gram142_right := by decide +kernel

private def box30328_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram142_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_14_gram143_run0 : Option (Grid 12) := box30328_14_gram143_run0Rows.map Grid.ofRows
private theorem box30328_14_gram143_run0_eq : (box30328_14_gram142_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_14_gram143_run0 := by decide +kernel

private theorem box30328_14_gram143_run : box30328_14_gram142_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_14_gram143_run0 :=
  box30328_14_gram143_run0_eq

def box30328_14_gram143 : Tree 12 := .close 1 0x7150
private theorem box30328_14_gram143_checked : box30328_14_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram143_run (by decide +kernel)

private def box30328_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram142_right.bind (run row30328Orientation.signs 22 0x86538562536263528532653263b882b6658386538253637286508230321080738753317053b731b771a56572))).map Grid.toRows)
private def box30328_14_gram144_run0 : Option (Grid 12) := box30328_14_gram144_run0Rows.map Grid.ofRows
private theorem box30328_14_gram144_run0_eq : (box30328_14_gram142_right.bind (run row30328Orientation.signs 22 0x86538562536263528532653263b882b6658386538253637286508230321080738753317053b731b771a56572)) = box30328_14_gram144_run0 := by decide +kernel

private theorem box30328_14_gram144_run : box30328_14_gram142_right.bind (run row30328Orientation.signs 22 0x86538562536263528532653263b882b6658386538253637286508230321080738753317053b731b771a56572) = box30328_14_gram144_run0 :=
  box30328_14_gram144_run0_eq

def box30328_14_gram144 : Tree 12 := .close 22 0x86538562536263528532653263b882b6658386538253637286508230321080738753317053b731b771a56572
private theorem box30328_14_gram144_checked : box30328_14_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram144_run (by decide +kernel)

def box30328_14_gram142 : Tree 12 := .split 10 0x65b065a0a6b0a1b0b073a0726072b37072507230 5 7 (-195644426075463) box30328_14_gram143 box30328_14_gram144
private theorem box30328_14_gram142_checked : box30328_14_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram142_run box30328_14_gram142_left_eq box30328_14_gram142_right_eq box30328_14_gram143_checked box30328_14_gram144_checked

def box30328_14_gram138 : Tree 12 := .split 14 0xb3a0a37072b571a5b052a051a1203120b210a0b5b0a5b052a0512150 0 7 (102264373771161) box30328_14_gram139 box30328_14_gram142
private theorem box30328_14_gram138_checked : box30328_14_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram132_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram138_run box30328_14_gram138_left_eq box30328_14_gram138_right_eq box30328_14_gram139_checked box30328_14_gram142_checked

def box30328_14_gram132 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (125440880142127) box30328_14_gram133 box30328_14_gram138
private theorem box30328_14_gram132_checked : box30328_14_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram131_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram132_run box30328_14_gram132_left_eq box30328_14_gram132_right_eq box30328_14_gram133_checked box30328_14_gram138_checked

private def box30328_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram131_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_14_gram145_run0 : Option (Grid 12) := box30328_14_gram145_run0Rows.map Grid.ofRows
private theorem box30328_14_gram145_run0_eq : (box30328_14_gram131_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_14_gram145_run0 := by decide +kernel

private theorem box30328_14_gram145_run : box30328_14_gram131_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_14_gram145_run0 :=
  box30328_14_gram145_run0_eq

private def box30328_14_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram145_run0 0 0 0 5 (125440880142127) false).map Grid.toRows)
private def box30328_14_gram145_left : Option (Grid 12) := box30328_14_gram145_leftRows.map Grid.ofRows
private theorem box30328_14_gram145_left_eq : splitChild? row30328Orientation.signs box30328_14_gram145_run0 0 0 0 5 (125440880142127) false = box30328_14_gram145_left := by decide +kernel

private def box30328_14_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram145_run0 0 0 0 5 (125440880142127) true).map Grid.toRows)
private def box30328_14_gram145_right : Option (Grid 12) := box30328_14_gram145_rightRows.map Grid.ofRows
private theorem box30328_14_gram145_right_eq : splitChild? row30328Orientation.signs box30328_14_gram145_run0 0 0 0 5 (125440880142127) true = box30328_14_gram145_right := by decide +kernel

private def box30328_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram145_left.bind (run row30328Orientation.signs 32 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b0a5b3a2a372a172b271a05132707120721072b571a5a172b052b2717120721072b5a0b571a5a172b052b271712072102150))).map Grid.toRows)
private def box30328_14_gram146_run0 : Option (Grid 12) := box30328_14_gram146_run0Rows.map Grid.ofRows
private theorem box30328_14_gram146_run0_eq : (box30328_14_gram145_left.bind (run row30328Orientation.signs 32 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b0a5b3a2a372a172b271a05132707120721072b571a5a172b052b2717120721072b5a0b571a5a172b052b271712072102150)) = box30328_14_gram146_run0 := by decide +kernel

private def box30328_14_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram146_run0.bind (run row30328Orientation.signs 32 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051))).map Grid.toRows)
private def box30328_14_gram146_run32 : Option (Grid 12) := box30328_14_gram146_run32Rows.map Grid.ofRows
private theorem box30328_14_gram146_run32_eq : (box30328_14_gram146_run0.bind (run row30328Orientation.signs 32 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051)) = box30328_14_gram146_run32 := by decide +kernel

private def box30328_14_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram146_run32.bind (run row30328Orientation.signs 16 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672))).map Grid.toRows)
private def box30328_14_gram146_run64 : Option (Grid 12) := box30328_14_gram146_run64Rows.map Grid.ofRows
private theorem box30328_14_gram146_run64_eq : (box30328_14_gram146_run32.bind (run row30328Orientation.signs 16 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672)) = box30328_14_gram146_run64 := by decide +kernel

private theorem box30328_14_gram146_run : box30328_14_gram145_left.bind (run row30328Orientation.signs 80 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b0a5b3a2a372a172b271a05132707120721072b571a5a172b052b2717120721072b5a0b571a5a172b052b271712072102150) = box30328_14_gram146_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b0a5b3a2a372a172b271a05132707120721072b571a5a172b052b2717120721072b5a0b571a5a172b052b271712072102150 box30328_14_gram146_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051 box30328_14_gram146_run32_eq (box30328_14_gram146_run64_eq))

def box30328_14_gram146 : Tree 12 := .close 80 0x653263b86583865363a2a67265b086a072a080a38073a8538753a25365a2a672a372637253203210a8b78753a253a37231705310321053b731b7b073b31031b7a0726072b071a051b3a07120721072b571a5b073a372a172a072b052b271a051b3a0327071203120721072b571a5b0a5b3a2a372a172b271a05132707120721072b571a5a172b052b2717120721072b5a0b571a5a172b052b271712072102150
private theorem box30328_14_gram146_checked : box30328_14_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram146_run (by decide +kernel)

private def box30328_14_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram145_right.bind (run row30328Orientation.signs 32 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172a072b052b271a051a1b0b3a072a032a0a37072b5a0b5b052b271a051a1b071b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_14_gram147_run0 : Option (Grid 12) := box30328_14_gram147_run0Rows.map Grid.ofRows
private theorem box30328_14_gram147_run0_eq : (box30328_14_gram145_right.bind (run row30328Orientation.signs 32 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172a072b052b271a051a1b0b3a072a032a0a37072b5a0b5b052b271a051a1b071b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_14_gram147_run0 := by decide +kernel

private def box30328_14_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram147_run0.bind (run row30328Orientation.signs 22 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172))).map Grid.toRows)
private def box30328_14_gram147_run32 : Option (Grid 12) := box30328_14_gram147_run32Rows.map Grid.ofRows
private theorem box30328_14_gram147_run32_eq : (box30328_14_gram147_run0.bind (run row30328Orientation.signs 22 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172)) = box30328_14_gram147_run32 := by decide +kernel

private theorem box30328_14_gram147_run : box30328_14_gram145_right.bind (run row30328Orientation.signs 54 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172a072b052b271a051a1b0b3a072a032a0a37072b5a0b5b052b271a051a1b071b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_14_gram147_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172a072b052b271a051a1b0b3a072a032a0a37072b5a0b5b052b271a051a1b071b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_14_gram147_run0_eq (box30328_14_gram147_run32_eq)

private def box30328_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram147_run32 0 0 0 7 (102264373771161) false).map Grid.toRows)
private def box30328_14_gram147_left : Option (Grid 12) := box30328_14_gram147_leftRows.map Grid.ofRows
private theorem box30328_14_gram147_left_eq : splitChild? row30328Orientation.signs box30328_14_gram147_run32 0 0 0 7 (102264373771161) false = box30328_14_gram147_left := by decide +kernel

private def box30328_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram147_run32 0 0 0 7 (102264373771161) true).map Grid.toRows)
private def box30328_14_gram147_right : Option (Grid 12) := box30328_14_gram147_rightRows.map Grid.ofRows
private theorem box30328_14_gram147_right_eq : splitChild? row30328Orientation.signs box30328_14_gram147_run32 0 0 0 7 (102264373771161) true = box30328_14_gram147_right := by decide +kernel

private def box30328_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram147_left.bind (run row30328Orientation.signs 32 0x80b660856583867380736372607287628732b07165b071b065a072a086705310321063b882b687b386738073a253a3726372a07260728732b07172a0b3703170))).map Grid.toRows)
private def box30328_14_gram148_run0 : Option (Grid 12) := box30328_14_gram148_run0Rows.map Grid.ofRows
private theorem box30328_14_gram148_run0_eq : (box30328_14_gram147_left.bind (run row30328Orientation.signs 32 0x80b660856583867380736372607287628732b07165b071b065a072a086705310321063b882b687b386738073a253a3726372a07260728732b07172a0b3703170)) = box30328_14_gram148_run0 := by decide +kernel

private theorem box30328_14_gram148_run : box30328_14_gram147_left.bind (run row30328Orientation.signs 32 0x80b660856583867380736372607287628732b07165b071b065a072a086705310321063b882b687b386738073a253a3726372a07260728732b07172a0b3703170) = box30328_14_gram148_run0 :=
  box30328_14_gram148_run0_eq

def box30328_14_gram148 : Tree 12 := .close 32 0x80b660856583867380736372607287628732b07165b071b065a072a086705310321063b882b687b386738073a253a3726372a07260728732b07172a0b3703170
private theorem box30328_14_gram148_checked : box30328_14_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram148_run (by decide +kernel)

private def box30328_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram147_right.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876265b086a072a063b882b680a38673a853a253825363a2a672a3726372a0726072873272a053103210a8b787b3b073a25365a2a372a07272a0b37031707230))).map Grid.toRows)
private def box30328_14_gram149_run0 : Option (Grid 12) := box30328_14_gram149_run0Rows.map Grid.ofRows
private theorem box30328_14_gram149_run0_eq : (box30328_14_gram147_right.bind (run row30328Orientation.signs 32 0x60b880b66085658380738653876265b086a072a063b882b680a38673a853a253825363a2a672a3726372a0726072873272a053103210a8b787b3b073a25365a2a372a07272a0b37031707230)) = box30328_14_gram149_run0 := by decide +kernel

private def box30328_14_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram149_run0.bind (run row30328Orientation.signs 6 0x60b880b66085658380738653))).map Grid.toRows)
private def box30328_14_gram149_run32 : Option (Grid 12) := box30328_14_gram149_run32Rows.map Grid.ofRows
private theorem box30328_14_gram149_run32_eq : (box30328_14_gram149_run0.bind (run row30328Orientation.signs 6 0x60b880b66085658380738653)) = box30328_14_gram149_run32 := by decide +kernel

private theorem box30328_14_gram149_run : box30328_14_gram147_right.bind (run row30328Orientation.signs 38 0x60b880b66085658380738653876265b086a072a063b882b680a38673a853a253825363a2a672a3726372a0726072873272a053103210a8b787b3b073a25365a2a372a07272a0b37031707230) = box30328_14_gram149_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x60b880b66085658380738653876265b086a072a063b882b680a38673a853a253825363a2a672a3726372a0726072873272a053103210a8b787b3b073a25365a2a372a07272a0b37031707230 box30328_14_gram149_run0_eq (box30328_14_gram149_run32_eq)

def box30328_14_gram149 : Tree 12 := .close 38 0x60b880b66085658380738653876265b086a072a063b882b680a38673a853a253825363a2a672a3726372a0726072873272a053103210a8b787b3b073a25365a2a372a07272a0b37031707230
private theorem box30328_14_gram149_checked : box30328_14_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram149_run (by decide +kernel)

def box30328_14_gram147 : Tree 12 := .split 54 0xa2538253823080738753a372a07272a053103210317053b731b7b073a05171b0b3a072b571a5b073a372a172a072b052b271a051a1b0b3a072a032a0a37072b5a0b5b052b271a051a1b071b072a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (102264373771161) box30328_14_gram148 box30328_14_gram149
private theorem box30328_14_gram147_checked : box30328_14_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram147_run box30328_14_gram147_left_eq box30328_14_gram147_right_eq box30328_14_gram148_checked box30328_14_gram149_checked

def box30328_14_gram145 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (125440880142127) box30328_14_gram146 box30328_14_gram147
private theorem box30328_14_gram145_checked : box30328_14_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram131_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram145_run box30328_14_gram145_left_eq box30328_14_gram145_right_eq box30328_14_gram146_checked box30328_14_gram147_checked

def box30328_14_gram131 : Tree 12 := .split 0 0x0 5 7 (-184730199710416) box30328_14_gram132 box30328_14_gram145
private theorem box30328_14_gram131_checked : box30328_14_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram131_run box30328_14_gram131_left_eq box30328_14_gram131_right_eq box30328_14_gram132_checked box30328_14_gram145_checked

def box30328_14_gram125 : Tree 12 := .split 1 0x2150 0 7 (90676120585678) box30328_14_gram126 box30328_14_gram131
theorem box30328_14_gram125_checked : box30328_14_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram125_run box30328_14_gram125_left_eq box30328_14_gram125_right_eq box30328_14_gram126_checked box30328_14_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
