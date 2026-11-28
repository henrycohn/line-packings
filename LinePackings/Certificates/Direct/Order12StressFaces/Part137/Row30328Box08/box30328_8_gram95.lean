module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram94_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
private def box30328_8_gram95_run0 : Option (Grid 12) := box30328_8_gram95_run0Rows.map Grid.ofRows
private theorem box30328_8_gram95_run0_eq : (box30328_8_gram94_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_8_gram95_run0 := by decide +kernel

private theorem box30328_8_gram95_run : box30328_8_gram94_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_8_gram95_run0 :=
  box30328_8_gram95_run0_eq

private def box30328_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram95_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram95_left : Option (Grid 12) := box30328_8_gram95_leftRows.map Grid.ofRows
private theorem box30328_8_gram95_left_eq : splitChild? row30328Orientation.signs box30328_8_gram95_run0 0 0 0 7 (88234466724835) false = box30328_8_gram95_left := by decide +kernel

private def box30328_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram95_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram95_right : Option (Grid 12) := box30328_8_gram95_rightRows.map Grid.ofRows
private theorem box30328_8_gram95_right_eq : splitChild? row30328Orientation.signs box30328_8_gram95_run0 0 0 0 7 (88234466724835) true = box30328_8_gram95_right := by decide +kernel

private theorem box30328_8_gram96_run : box30328_8_gram95_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram95_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram95_left

private def box30328_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram95_left 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram96_left : Option (Grid 12) := box30328_8_gram96_leftRows.map Grid.ofRows
private theorem box30328_8_gram96_left_eq : splitChild? row30328Orientation.signs box30328_8_gram95_left 0 0 5 7 (-182993752662158) false = box30328_8_gram96_left := by decide +kernel

private def box30328_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram95_left 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram96_right : Option (Grid 12) := box30328_8_gram96_rightRows.map Grid.ofRows
private theorem box30328_8_gram96_right_eq : splitChild? row30328Orientation.signs box30328_8_gram95_left 0 0 5 7 (-182993752662158) true = box30328_8_gram96_right := by decide +kernel

private def box30328_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram96_left.bind (run row30328Orientation.signs 32 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b790a792a672b571a5a672a372b052b271b071a05171b0b3a072a032a0a670a370a12071a5b0a5a172a0726072b052a05172a0712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram97_run0 : Option (Grid 12) := box30328_8_gram97_run0Rows.map Grid.ofRows
private theorem box30328_8_gram97_run0_eq : (box30328_8_gram96_left.bind (run row30328Orientation.signs 32 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b790a792a672b571a5a672a372b052b271b071a05171b0b3a072a032a0a670a370a12071a5b0a5a172a0726072b052a05172a0712072b5a1b5a0b5b2a571a5ba75)) = box30328_8_gram97_run0 := by decide +kernel

private def box30328_8_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram97_run0.bind (run row30328Orientation.signs 32 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b7))).map Grid.toRows)
private def box30328_8_gram97_run32 : Option (Grid 12) := box30328_8_gram97_run32Rows.map Grid.ofRows
private theorem box30328_8_gram97_run32_eq : (box30328_8_gram97_run0.bind (run row30328Orientation.signs 32 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b7)) = box30328_8_gram97_run32 := by decide +kernel

private def box30328_8_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram97_run32.bind (run row30328Orientation.signs 31 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a372))).map Grid.toRows)
private def box30328_8_gram97_run64 : Option (Grid 12) := box30328_8_gram97_run64Rows.map Grid.ofRows
private theorem box30328_8_gram97_run64_eq : (box30328_8_gram97_run32.bind (run row30328Orientation.signs 31 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a372)) = box30328_8_gram97_run64 := by decide +kernel

private theorem box30328_8_gram97_run : box30328_8_gram96_left.bind (run row30328Orientation.signs 95 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b790a792a672b571a5a672a372b052b271b071a05171b0b3a072a032a0a670a370a12071a5b0a5a172a0726072b052a05172a0712072b5a1b5a0b5b2a571a5ba75) = box30328_8_gram97_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b790a792a672b571a5a672a372b052b271b071a05171b0b3a072a032a0a670a370a12071a5b0a5a172a0726072b052a05172a0712072b5a1b5a0b5b2a571a5ba75 box30328_8_gram97_run0_eq (run_from_eq row30328Orientation.signs 32 31 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b7 box30328_8_gram97_run32_eq (box30328_8_gram97_run64_eq))

def box30328_8_gram97 : Tree 12 := .close 95 0xa3929382987287329841934197a032a0813031b782b680b692769176907682738653a25397a293a290a2a372637272a032a061a992b686b58765a253a37291726172a07260726052a6b065b0a1b071b0b9a097a093a0b2a072a0321043b853b790a2a672a0726072b07171b072a0ba70b370a270b17031707120b31031b790a792a672b571a5a672a372b052b271b071a05171b0b3a072a032a0a670a370a12071a5b0a5a172a0726072b052a05172a0712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_8_gram97_checked : box30328_8_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram97_run (by decide +kernel)

private def box30328_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram96_right.bind (run row30328Orientation.signs 13 0xb17071a5b075a172b052b27171207210b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram98_run0 : Option (Grid 12) := box30328_8_gram98_run0Rows.map Grid.ofRows
private theorem box30328_8_gram98_run0_eq : (box30328_8_gram96_right.bind (run row30328Orientation.signs 13 0xb17071a5b075a172b052b27171207210b0a772b5b2a571a5ba75)) = box30328_8_gram98_run0 := by decide +kernel

private theorem box30328_8_gram98_run : box30328_8_gram96_right.bind (run row30328Orientation.signs 13 0xb17071a5b075a172b052b27171207210b0a772b5b2a571a5ba75) = box30328_8_gram98_run0 :=
  box30328_8_gram98_run0_eq

def box30328_8_gram98 : Tree 12 := .close 13 0xb17071a5b075a172b052b27171207210b0a772b5b2a571a5ba75
private theorem box30328_8_gram98_checked : box30328_8_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram98_run (by decide +kernel)

def box30328_8_gram96 : Tree 12 := .split 0 0x0 5 7 (-182993752662158) box30328_8_gram97 box30328_8_gram98
private theorem box30328_8_gram96_checked : box30328_8_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram96_run box30328_8_gram96_left_eq box30328_8_gram96_right_eq box30328_8_gram97_checked box30328_8_gram98_checked

private def box30328_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram95_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230))).map Grid.toRows)
private def box30328_8_gram99_run0 : Option (Grid 12) := box30328_8_gram99_run0Rows.map Grid.ofRows
private theorem box30328_8_gram99_run0_eq : (box30328_8_gram95_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230)) = box30328_8_gram99_run0 := by decide +kernel

private theorem box30328_8_gram99_run : box30328_8_gram95_right.bind (run row30328Orientation.signs 6 0x72a0a07272a0a07272a07230) = box30328_8_gram99_run0 :=
  box30328_8_gram99_run0_eq

private def box30328_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram99_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram99_left : Option (Grid 12) := box30328_8_gram99_leftRows.map Grid.ofRows
private theorem box30328_8_gram99_left_eq : splitChild? row30328Orientation.signs box30328_8_gram99_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram99_left := by decide +kernel

private def box30328_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram99_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram99_right : Option (Grid 12) := box30328_8_gram99_rightRows.map Grid.ofRows
private theorem box30328_8_gram99_right_eq : splitChild? row30328Orientation.signs box30328_8_gram99_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram99_right := by decide +kernel

private def box30328_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram99_left.bind (run row30328Orientation.signs 32 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051a1b071b0b3a0b2a0a370a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram100_run0 : Option (Grid 12) := box30328_8_gram100_run0Rows.map Grid.ofRows
private theorem box30328_8_gram100_run0_eq : (box30328_8_gram99_left.bind (run row30328Orientation.signs 32 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051a1b071b0b3a0b2a0a370a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75)) = box30328_8_gram100_run0 := by decide +kernel

private def box30328_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram100_run0.bind (run row30328Orientation.signs 13 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051))).map Grid.toRows)
private def box30328_8_gram100_run32 : Option (Grid 12) := box30328_8_gram100_run32Rows.map Grid.ofRows
private theorem box30328_8_gram100_run32_eq : (box30328_8_gram100_run0.bind (run row30328Orientation.signs 13 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051)) = box30328_8_gram100_run32 := by decide +kernel

private theorem box30328_8_gram100_run : box30328_8_gram99_left.bind (run row30328Orientation.signs 45 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051a1b071b0b3a0b2a0a370a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75) = box30328_8_gram100_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051a1b071b0b3a0b2a0a370a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 box30328_8_gram100_run0_eq (box30328_8_gram100_run32_eq)

private def box30328_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram100_run32 0 0 0 5 (123399230123297) false).map Grid.toRows)
private def box30328_8_gram100_left : Option (Grid 12) := box30328_8_gram100_leftRows.map Grid.ofRows
private theorem box30328_8_gram100_left_eq : splitChild? row30328Orientation.signs box30328_8_gram100_run32 0 0 0 5 (123399230123297) false = box30328_8_gram100_left := by decide +kernel

private def box30328_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram100_run32 0 0 0 5 (123399230123297) true).map Grid.toRows)
private def box30328_8_gram100_right : Option (Grid 12) := box30328_8_gram100_rightRows.map Grid.ofRows
private theorem box30328_8_gram100_right_eq : splitChild? row30328Orientation.signs box30328_8_gram100_run32 0 0 0 5 (123399230123297) true = box30328_8_gram100_right := by decide +kernel

private def box30328_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram100_left.bind (run row30328Orientation.signs 12 0x65b0607231b772b5b2503120421065b2b052a051b2502150))).map Grid.toRows)
private def box30328_8_gram101_run0 : Option (Grid 12) := box30328_8_gram101_run0Rows.map Grid.ofRows
private theorem box30328_8_gram101_run0_eq : (box30328_8_gram100_left.bind (run row30328Orientation.signs 12 0x65b0607231b772b5b2503120421065b2b052a051b2502150)) = box30328_8_gram101_run0 := by decide +kernel

private theorem box30328_8_gram101_run : box30328_8_gram100_left.bind (run row30328Orientation.signs 12 0x65b0607231b772b5b2503120421065b2b052a051b2502150) = box30328_8_gram101_run0 :=
  box30328_8_gram101_run0_eq

private def box30328_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram101_run0 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram101_left : Option (Grid 12) := box30328_8_gram101_leftRows.map Grid.ofRows
private theorem box30328_8_gram101_left_eq : splitChild? row30328Orientation.signs box30328_8_gram101_run0 0 0 0 7 (99956054524322) false = box30328_8_gram101_left := by decide +kernel

private def box30328_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram101_run0 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram101_right : Option (Grid 12) := box30328_8_gram101_rightRows.map Grid.ofRows
private theorem box30328_8_gram101_right_eq : splitChild? row30328Orientation.signs box30328_8_gram101_run0 0 0 0 7 (99956054524322) true = box30328_8_gram101_right := by decide +kernel

private def box30328_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram101_left.bind (run row30328Orientation.signs 32 0xa4324361643164a942a963b89276865397a263726172a432a6b065b072a0ba7063b892a68673a253a672a3726372a0726072427153207410321053b787b3b0734231403171b0b37031707210))).map Grid.toRows)
private def box30328_8_gram102_run0 : Option (Grid 12) := box30328_8_gram102_run0Rows.map Grid.ofRows
private theorem box30328_8_gram102_run0_eq : (box30328_8_gram101_left.bind (run row30328Orientation.signs 32 0xa4324361643164a942a963b89276865397a263726172a432a6b065b072a0ba7063b892a68673a253a672a3726372a0726072427153207410321053b787b3b0734231403171b0b37031707210)) = box30328_8_gram102_run0 := by decide +kernel

private def box30328_8_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram102_run0.bind (run row30328Orientation.signs 6 0xa4324361643164a942a963b8))).map Grid.toRows)
private def box30328_8_gram102_run32 : Option (Grid 12) := box30328_8_gram102_run32Rows.map Grid.ofRows
private theorem box30328_8_gram102_run32_eq : (box30328_8_gram102_run0.bind (run row30328Orientation.signs 6 0xa4324361643164a942a963b8)) = box30328_8_gram102_run32 := by decide +kernel

private theorem box30328_8_gram102_run : box30328_8_gram101_left.bind (run row30328Orientation.signs 38 0xa4324361643164a942a963b89276865397a263726172a432a6b065b072a0ba7063b892a68673a253a672a3726372a0726072427153207410321053b787b3b0734231403171b0b37031707210) = box30328_8_gram102_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa4324361643164a942a963b89276865397a263726172a432a6b065b072a0ba7063b892a68673a253a672a3726372a0726072427153207410321053b787b3b0734231403171b0b37031707210 box30328_8_gram102_run0_eq (box30328_8_gram102_run32_eq)

def box30328_8_gram102 : Tree 12 := .close 38 0xa4324361643164a942a963b89276865397a263726172a432a6b065b072a0ba7063b892a68673a253a672a3726372a0726072427153207410321053b787b3b0734231403171b0b37031707210
private theorem box30328_8_gram102_checked : box30328_8_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram101_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram102_run (by decide +kernel)

private def box30328_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram101_right.bind (run row30328Orientation.signs 26 0x87628732763263b882b6b26565838653825363a26372a6b065b072a0865082305320321053b7b07380736572a072607231707230))).map Grid.toRows)
private def box30328_8_gram103_run0 : Option (Grid 12) := box30328_8_gram103_run0Rows.map Grid.ofRows
private theorem box30328_8_gram103_run0_eq : (box30328_8_gram101_right.bind (run row30328Orientation.signs 26 0x87628732763263b882b6b26565838653825363a26372a6b065b072a0865082305320321053b7b07380736572a072607231707230)) = box30328_8_gram103_run0 := by decide +kernel

private theorem box30328_8_gram103_run : box30328_8_gram101_right.bind (run row30328Orientation.signs 26 0x87628732763263b882b6b26565838653825363a26372a6b065b072a0865082305320321053b7b07380736572a072607231707230) = box30328_8_gram103_run0 :=
  box30328_8_gram103_run0_eq

def box30328_8_gram103 : Tree 12 := .close 26 0x87628732763263b882b6b26565838653825363a26372a6b065b072a0865082305320321053b7b07380736572a072607231707230
private theorem box30328_8_gram103_checked : box30328_8_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram103_run (by decide +kernel)

def box30328_8_gram101 : Tree 12 := .split 12 0x65b0607231b772b5b2503120421065b2b052a051b2502150 0 7 (99956054524322) box30328_8_gram102 box30328_8_gram103
private theorem box30328_8_gram101_checked : box30328_8_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram100_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram101_run box30328_8_gram101_left_eq box30328_8_gram101_right_eq box30328_8_gram102_checked box30328_8_gram103_checked

private def box30328_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram100_right.bind (run row30328Orientation.signs 5 0x31b73120b052a0512150))).map Grid.toRows)
private def box30328_8_gram104_run0 : Option (Grid 12) := box30328_8_gram104_run0Rows.map Grid.ofRows
private theorem box30328_8_gram104_run0_eq : (box30328_8_gram100_right.bind (run row30328Orientation.signs 5 0x31b73120b052a0512150)) = box30328_8_gram104_run0 := by decide +kernel

private theorem box30328_8_gram104_run : box30328_8_gram100_right.bind (run row30328Orientation.signs 5 0x31b73120b052a0512150) = box30328_8_gram104_run0 :=
  box30328_8_gram104_run0_eq

private def box30328_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram104_run0 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram104_left : Option (Grid 12) := box30328_8_gram104_leftRows.map Grid.ofRows
private theorem box30328_8_gram104_left_eq : splitChild? row30328Orientation.signs box30328_8_gram104_run0 0 0 0 7 (99956054524322) false = box30328_8_gram104_left := by decide +kernel

private def box30328_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram104_run0 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram104_right : Option (Grid 12) := box30328_8_gram104_rightRows.map Grid.ofRows
private theorem box30328_8_gram104_right_eq : splitChild? row30328Orientation.signs box30328_8_gram104_run0 0 0 0 7 (99956054524322) true = box30328_8_gram104_right := by decide +kernel

private def box30328_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram104_left.bind (run row30328Orientation.signs 25 0x6073605263b86583865363b886baa853a3726372a6b065b065a072a0ba70a670ba50321053b7b073a072607272a0b3703170))).map Grid.toRows)
private def box30328_8_gram105_run0 : Option (Grid 12) := box30328_8_gram105_run0Rows.map Grid.ofRows
private theorem box30328_8_gram105_run0_eq : (box30328_8_gram104_left.bind (run row30328Orientation.signs 25 0x6073605263b86583865363b886baa853a3726372a6b065b065a072a0ba70a670ba50321053b7b073a072607272a0b3703170)) = box30328_8_gram105_run0 := by decide +kernel

private theorem box30328_8_gram105_run : box30328_8_gram104_left.bind (run row30328Orientation.signs 25 0x6073605263b86583865363b886baa853a3726372a6b065b065a072a0ba70a670ba50321053b7b073a072607272a0b3703170) = box30328_8_gram105_run0 :=
  box30328_8_gram105_run0_eq

def box30328_8_gram105 : Tree 12 := .close 25 0x6073605263b86583865363b886baa853a3726372a6b065b065a072a0ba70a670ba50321053b7b073a072607272a0b3703170
private theorem box30328_8_gram105_checked : box30328_8_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram104_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram105_run (by decide +kernel)

private def box30328_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram104_right.bind (run row30328Orientation.signs 27 0x7063605263b86583865365b065a086ba63b88673a85363a2a37263726072a6b072a0ba50321053b787b3b073a0726072b37031707230))).map Grid.toRows)
private def box30328_8_gram106_run0 : Option (Grid 12) := box30328_8_gram106_run0Rows.map Grid.ofRows
private theorem box30328_8_gram106_run0_eq : (box30328_8_gram104_right.bind (run row30328Orientation.signs 27 0x7063605263b86583865365b065a086ba63b88673a85363a2a37263726072a6b072a0ba50321053b787b3b073a0726072b37031707230)) = box30328_8_gram106_run0 := by decide +kernel

private theorem box30328_8_gram106_run : box30328_8_gram104_right.bind (run row30328Orientation.signs 27 0x7063605263b86583865365b065a086ba63b88673a85363a2a37263726072a6b072a0ba50321053b787b3b073a0726072b37031707230) = box30328_8_gram106_run0 :=
  box30328_8_gram106_run0_eq

def box30328_8_gram106 : Tree 12 := .close 27 0x7063605263b86583865365b065a086ba63b88673a85363a2a37263726072a6b072a0ba50321053b787b3b073a0726072b37031707230
private theorem box30328_8_gram106_checked : box30328_8_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram104_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram106_run (by decide +kernel)

def box30328_8_gram104 : Tree 12 := .split 5 0x31b73120b052a0512150 0 7 (99956054524322) box30328_8_gram105 box30328_8_gram106
private theorem box30328_8_gram104_checked : box30328_8_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram100_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram104_run box30328_8_gram104_left_eq box30328_8_gram104_right_eq box30328_8_gram105_checked box30328_8_gram106_checked

def box30328_8_gram100 : Tree 12 := .split 45 0x43b8b370b073b3a0a37272a0321031b772b5a0b571a5b052a051a1b071b0b3a0b2a0a370a0b571a5b073b052a051a1b0b3a0b2a0a370a0b5b073b052a051a1b0b3a0b2a0b073b3a0a370a0b5b0a5b052a051a8b5a1b5b2a5ba75 0 5 (123399230123297) box30328_8_gram101 box30328_8_gram104
private theorem box30328_8_gram100_checked : box30328_8_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram99_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram100_run box30328_8_gram100_left_eq box30328_8_gram100_right_eq box30328_8_gram101_checked box30328_8_gram104_checked

private def box30328_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram99_right.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b5b073a372a072b052b271b3a072a03270b073b3a2a372a07272a03270721071a5a072b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram107_run0 : Option (Grid 12) := box30328_8_gram107_run0Rows.map Grid.ofRows
private theorem box30328_8_gram107_run0_eq : (box30328_8_gram99_right.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b5b073a372a072b052b271b3a072a03270b073b3a2a372a07272a03270721071a5a072b052a051712072b5a1b5b2a5ba75)) = box30328_8_gram107_run0 := by decide +kernel

private def box30328_8_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram107_run0.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072))).map Grid.toRows)
private def box30328_8_gram107_run32 : Option (Grid 12) := box30328_8_gram107_run32Rows.map Grid.ofRows
private theorem box30328_8_gram107_run32_eq : (box30328_8_gram107_run0.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072)) = box30328_8_gram107_run32 := by decide +kernel

private def box30328_8_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram107_run32.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b3703170))).map Grid.toRows)
private def box30328_8_gram107_run64 : Option (Grid 12) := box30328_8_gram107_run64Rows.map Grid.ofRows
private theorem box30328_8_gram107_run64_eq : (box30328_8_gram107_run32.bind (run row30328Orientation.signs 32 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b3703170)) = box30328_8_gram107_run64 := by decide +kernel

private def box30328_8_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram107_run64.bind (run row30328Orientation.signs 11 0x652060b880b660856583807386536372876265b086a0))).map Grid.toRows)
private def box30328_8_gram107_run96 : Option (Grid 12) := box30328_8_gram107_run96Rows.map Grid.ofRows
private theorem box30328_8_gram107_run96_eq : (box30328_8_gram107_run64.bind (run row30328Orientation.signs 11 0x652060b880b660856583807386536372876265b086a0)) = box30328_8_gram107_run96 := by decide +kernel

private theorem box30328_8_gram107_run : box30328_8_gram99_right.bind (run row30328Orientation.signs 107 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b5b073a372a072b052b271b3a072a03270b073b3a2a372a07272a03270721071a5a072b052a051712072b5a1b5b2a5ba75) = box30328_8_gram107_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b5b073a372a072b052b271b3a072a03270b073b3a2a372a07272a03270721071a5a072b052a051712072b5a1b5b2a5ba75 box30328_8_gram107_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072 box30328_8_gram107_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b3703170 box30328_8_gram107_run64_eq (box30328_8_gram107_run96_eq)))

def box30328_8_gram107 : Tree 12 := .close 107 0x652060b880b660856583807386536372876265b086a072a032a082b680a38673a8538753a253825365a2a672a3726372a0726072a6b072a0823053203210a8b787b380738753a253a372a072607272a032a0b37031705320321053b731b7b073a372a072a05171b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a072b5b073a372a072b052b271b3a072a03270b073b3a2a372a07272a03270721071a5a072b052a051712072b5a1b5b2a5ba75
private theorem box30328_8_gram107_checked : box30328_8_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram99_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram107_run (by decide +kernel)

def box30328_8_gram99 : Tree 12 := .split 6 0x72a0a07272a0a07272a07230 5 7 (-182993752662158) box30328_8_gram100 box30328_8_gram107
private theorem box30328_8_gram99_checked : box30328_8_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram95_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram99_run box30328_8_gram99_left_eq box30328_8_gram99_right_eq box30328_8_gram100_checked box30328_8_gram107_checked

def box30328_8_gram95 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (88234466724835) box30328_8_gram96 box30328_8_gram99
theorem box30328_8_gram95_checked : box30328_8_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram94_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram95_run box30328_8_gram95_left_eq box30328_8_gram95_right_eq box30328_8_gram96_checked box30328_8_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
