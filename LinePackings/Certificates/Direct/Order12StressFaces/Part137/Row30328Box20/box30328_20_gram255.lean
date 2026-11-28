module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram254_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150))).map Grid.toRows)
private def box30328_20_gram255_run0 : Option (Grid 12) := box30328_20_gram255_run0Rows.map Grid.ofRows
private theorem box30328_20_gram255_run0_eq : (box30328_20_gram254_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150)) = box30328_20_gram255_run0 := by decide +kernel

private theorem box30328_20_gram255_run : box30328_20_gram254_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150) = box30328_20_gram255_run0 :=
  box30328_20_gram255_run0_eq

private def box30328_20_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram255_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
private def box30328_20_gram255_left : Option (Grid 12) := box30328_20_gram255_leftRows.map Grid.ofRows
private theorem box30328_20_gram255_left_eq : splitChild? row30328Orientation.signs box30328_20_gram255_run0 0 0 0 7 (47313374026382) false = box30328_20_gram255_left := by decide +kernel

private def box30328_20_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram255_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
private def box30328_20_gram255_right : Option (Grid 12) := box30328_20_gram255_rightRows.map Grid.ofRows
private theorem box30328_20_gram255_right_eq : splitChild? row30328Orientation.signs box30328_20_gram255_run0 0 0 0 7 (47313374026382) true = box30328_20_gram255_right := by decide +kernel

private def box30328_20_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram255_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_20_gram256_run0 : Option (Grid 12) := box30328_20_gram256_run0Rows.map Grid.ofRows
private theorem box30328_20_gram256_run0_eq : (box30328_20_gram255_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_20_gram256_run0 := by decide +kernel

private theorem box30328_20_gram256_run : box30328_20_gram255_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_20_gram256_run0 :=
  box30328_20_gram256_run0_eq

private def box30328_20_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram256_run0 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram256_left : Option (Grid 12) := box30328_20_gram256_leftRows.map Grid.ofRows
private theorem box30328_20_gram256_left_eq : splitChild? row30328Orientation.signs box30328_20_gram256_run0 0 0 5 7 (-186531036850064) false = box30328_20_gram256_left := by decide +kernel

private def box30328_20_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram256_run0 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram256_right : Option (Grid 12) := box30328_20_gram256_rightRows.map Grid.ofRows
private theorem box30328_20_gram256_right_eq : splitChild? row30328Orientation.signs box30328_20_gram256_run0 0 0 5 7 (-186531036850064) true = box30328_20_gram256_right := by decide +kernel

private def box30328_20_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram256_left.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0b2a072a0ba70a670a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram257_run0 : Option (Grid 12) := box30328_20_gram257_run0Rows.map Grid.ofRows
private theorem box30328_20_gram257_run0_eq : (box30328_20_gram256_left.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0b2a072a0ba70a670a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_20_gram257_run0 := by decide +kernel

private def box30328_20_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram257_run0.bind (run row30328Orientation.signs 22 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0))).map Grid.toRows)
private def box30328_20_gram257_run32 : Option (Grid 12) := box30328_20_gram257_run32Rows.map Grid.ofRows
private theorem box30328_20_gram257_run32_eq : (box30328_20_gram257_run0.bind (run row30328Orientation.signs 22 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0)) = box30328_20_gram257_run32 := by decide +kernel

private theorem box30328_20_gram257_run : box30328_20_gram256_left.bind (run row30328Orientation.signs 54 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0b2a072a0ba70a670a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_20_gram257_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0b2a072a0ba70a670a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_20_gram257_run0_eq (box30328_20_gram257_run32_eq)

def box30328_20_gram257 : Tree 12 := .close 54 0x61a9a67291726172a6b076b0a1b071b097a072a0ba7092a6b0a290a2a672a0726072b071a051ba21a1b071b0b2a072a0ba70a670a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a072b052b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_20_gram257_checked : box30328_20_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram257_run (by decide +kernel)

private def box30328_20_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram256_right.bind (run row30328Orientation.signs 28 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram258_run0 : Option (Grid 12) := box30328_20_gram258_run0Rows.map Grid.ofRows
private theorem box30328_20_gram258_run0_eq : (box30328_20_gram256_right.bind (run row30328Orientation.signs 28 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_20_gram258_run0 := by decide +kernel

private theorem box30328_20_gram258_run : box30328_20_gram256_right.bind (run row30328Orientation.signs 28 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_20_gram258_run0 :=
  box30328_20_gram258_run0_eq

def box30328_20_gram258 : Tree 12 := .close 28 0xba70ba10a0b7b052b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_20_gram258_checked : box30328_20_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram258_run (by decide +kernel)

def box30328_20_gram256 : Tree 12 := .split 1 0x72a0 5 7 (-186531036850064) box30328_20_gram257 box30328_20_gram258
private theorem box30328_20_gram256_checked : box30328_20_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram255_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram256_run box30328_20_gram256_left_eq box30328_20_gram256_right_eq box30328_20_gram257_checked box30328_20_gram258_checked

private theorem box30328_20_gram259_run : box30328_20_gram255_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram255_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram255_right

private def box30328_20_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram255_right 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram259_left : Option (Grid 12) := box30328_20_gram259_leftRows.map Grid.ofRows
private theorem box30328_20_gram259_left_eq : splitChild? row30328Orientation.signs box30328_20_gram255_right 0 0 5 7 (-186531036850064) false = box30328_20_gram259_left := by decide +kernel

private def box30328_20_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram255_right 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram259_right : Option (Grid 12) := box30328_20_gram259_rightRows.map Grid.ofRows
private theorem box30328_20_gram259_right_eq : splitChild? row30328Orientation.signs box30328_20_gram255_right 0 0 5 7 (-186531036850064) true = box30328_20_gram259_right := by decide +kernel

private def box30328_20_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram259_left.bind (run row30328Orientation.signs 11 0x72b571a5a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram260_run0 : Option (Grid 12) := box30328_20_gram260_run0Rows.map Grid.ofRows
private theorem box30328_20_gram260_run0_eq : (box30328_20_gram259_left.bind (run row30328Orientation.signs 11 0x72b571a5a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_20_gram260_run0 := by decide +kernel

private theorem box30328_20_gram260_run : box30328_20_gram259_left.bind (run row30328Orientation.signs 11 0x72b571a5a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_20_gram260_run0 :=
  box30328_20_gram260_run0_eq

private def box30328_20_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram260_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram260_left : Option (Grid 12) := box30328_20_gram260_leftRows.map Grid.ofRows
private theorem box30328_20_gram260_left_eq : splitChild? row30328Orientation.signs box30328_20_gram260_run0 0 0 0 5 (173305477418108) false = box30328_20_gram260_left := by decide +kernel

private def box30328_20_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram260_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram260_right : Option (Grid 12) := box30328_20_gram260_rightRows.map Grid.ofRows
private theorem box30328_20_gram260_right_eq : splitChild? row30328Orientation.signs box30328_20_gram260_run0 0 0 0 5 (173305477418108) true = box30328_20_gram260_right := by decide +kernel

private def box30328_20_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram260_left.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052b271a051ba21a6b0a1b071b072a0ba70a0b5b1a5a1726072b052b271a051ba21a1b071b072a0a0b5b0a5b052b271a051a1b071b072a0a072b052b071a0512150))).map Grid.toRows)
private def box30328_20_gram261_run0 : Option (Grid 12) := box30328_20_gram261_run0Rows.map Grid.ofRows
private theorem box30328_20_gram261_run0_eq : (box30328_20_gram260_left.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052b271a051ba21a6b0a1b071b072a0ba70a0b5b1a5a1726072b052b271a051ba21a1b071b072a0a0b5b0a5b052b271a051a1b071b072a0a072b052b071a0512150)) = box30328_20_gram261_run0 := by decide +kernel

private def box30328_20_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram261_run0.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052))).map Grid.toRows)
private def box30328_20_gram261_run32 : Option (Grid 12) := box30328_20_gram261_run32Rows.map Grid.ofRows
private theorem box30328_20_gram261_run32_eq : (box30328_20_gram261_run0.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052)) = box30328_20_gram261_run32 := by decide +kernel

private def box30328_20_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram261_run32.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0))).map Grid.toRows)
private def box30328_20_gram261_run64 : Option (Grid 12) := box30328_20_gram261_run64Rows.map Grid.ofRows
private theorem box30328_20_gram261_run64_eq : (box30328_20_gram261_run32.bind (run row30328Orientation.signs 32 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0)) = box30328_20_gram261_run64 := by decide +kernel

private def box30328_20_gram261_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram261_run64.bind (run row30328Orientation.signs 12 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0))).map Grid.toRows)
private def box30328_20_gram261_run96 : Option (Grid 12) := box30328_20_gram261_run96Rows.map Grid.ofRows
private theorem box30328_20_gram261_run96_eq : (box30328_20_gram261_run64.bind (run row30328Orientation.signs 12 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0)) = box30328_20_gram261_run96 := by decide +kernel

private theorem box30328_20_gram261_run : box30328_20_gram260_left.bind (run row30328Orientation.signs 108 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052b271a051ba21a6b0a1b071b072a0ba70a0b5b1a5a1726072b052b271a051ba21a1b071b072a0a0b5b0a5b052b271a051a1b071b072a0a072b052b071a0512150) = box30328_20_gram261_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052b271a051ba21a6b0a1b071b072a0ba70a0b5b1a5a1726072b052b271a051ba21a1b071b072a0a0b5b0a5b052b271a051a1b071b072a0a072b052b071a0512150 box30328_20_gram261_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052 box30328_20_gram261_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0 box30328_20_gram261_run64_eq (box30328_20_gram261_run96_eq)))

private def box30328_20_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram261_run96 0 0 0 7 (58767201607448) false).map Grid.toRows)
private def box30328_20_gram261_left : Option (Grid 12) := box30328_20_gram261_leftRows.map Grid.ofRows
private theorem box30328_20_gram261_left_eq : splitChild? row30328Orientation.signs box30328_20_gram261_run96 0 0 0 7 (58767201607448) false = box30328_20_gram261_left := by decide +kernel

private def box30328_20_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram261_run96 0 0 0 7 (58767201607448) true).map Grid.toRows)
private def box30328_20_gram261_right : Option (Grid 12) := box30328_20_gram261_rightRows.map Grid.ofRows
private theorem box30328_20_gram261_right_eq : splitChild? row30328Orientation.signs box30328_20_gram261_run96 0 0 0 7 (58767201607448) true = box30328_20_gram261_right := by decide +kernel

private def box30328_20_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram261_left.bind (run row30328Orientation.signs 27 0xb762b2617261762176b0b2a072a021ba61a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b0a1b071b097a072a0ba70))).map Grid.toRows)
private def box30328_20_gram262_run0 : Option (Grid 12) := box30328_20_gram262_run0Rows.map Grid.ofRows
private theorem box30328_20_gram262_run0_eq : (box30328_20_gram261_left.bind (run row30328Orientation.signs 27 0xb762b2617261762176b0b2a072a021ba61a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b0a1b071b097a072a0ba70)) = box30328_20_gram262_run0 := by decide +kernel

private theorem box30328_20_gram262_run : box30328_20_gram261_left.bind (run row30328Orientation.signs 27 0xb762b2617261762176b0b2a072a021ba61a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b0a1b071b097a072a0ba70) = box30328_20_gram262_run0 :=
  box30328_20_gram262_run0_eq

def box30328_20_gram262 : Tree 12 := .close 27 0xb762b2617261762176b0b2a072a021ba61a9a0b5b0a5b1a2a672a172917261726072b052a2b1b271a051a6b0a1b071b097a072a0ba70
private theorem box30328_20_gram262_checked : box30328_20_gram262.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram261_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram262_run (by decide +kernel)

private def box30328_20_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram261_right.bind (run row30328Orientation.signs 32 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b37063703270531063b8a3b753b792a6a2b5a0b5b1a5b0a5867382738073a8538753a6726072b052a051ba21a6b076b0a1b0b2a072a0ba70b370637053703170b3104210))).map Grid.toRows)
private def box30328_20_gram263_run0 : Option (Grid 12) := box30328_20_gram263_run0Rows.map Grid.ofRows
private theorem box30328_20_gram263_run0_eq : (box30328_20_gram261_right.bind (run row30328Orientation.signs 32 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b37063703270531063b8a3b753b792a6a2b5a0b5b1a5b0a5867382738073a8538753a6726072b052a051ba21a6b076b0a1b0b2a072a0ba70b370637053703170b3104210)) = box30328_20_gram263_run0 := by decide +kernel

private def box30328_20_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram263_run0.bind (run row30328Orientation.signs 32 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b3706370))).map Grid.toRows)
private def box30328_20_gram263_run32 : Option (Grid 12) := box30328_20_gram263_run32Rows.map Grid.ofRows
private theorem box30328_20_gram263_run32_eq : (box30328_20_gram263_run0.bind (run row30328Orientation.signs 32 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b3706370)) = box30328_20_gram263_run32 := by decide +kernel

private def box30328_20_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram263_run32.bind (run row30328Orientation.signs 14 0x63416431317064a961a963b88653a48291726172a8326532a6b076b0))).map Grid.toRows)
private def box30328_20_gram263_run64 : Option (Grid 12) := box30328_20_gram263_run64Rows.map Grid.ofRows
private theorem box30328_20_gram263_run64_eq : (box30328_20_gram263_run32.bind (run row30328Orientation.signs 14 0x63416431317064a961a963b88653a48291726172a8326532a6b076b0)) = box30328_20_gram263_run64 := by decide +kernel

private theorem box30328_20_gram263_run : box30328_20_gram261_right.bind (run row30328Orientation.signs 78 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b37063703270531063b8a3b753b792a6a2b5a0b5b1a5b0a5867382738073a8538753a6726072b052a051ba21a6b076b0a1b0b2a072a0ba70b370637053703170b3104210) = box30328_20_gram263_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b37063703270531063b8a3b753b792a6a2b5a0b5b1a5b0a5867382738073a8538753a6726072b052a051ba21a6b076b0a1b0b2a072a0ba70b370637053703170b3104210 box30328_20_gram263_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b3706370 box30328_20_gram263_run32_eq (box30328_20_gram263_run64_eq))

def box30328_20_gram263 : Tree 12 := .close 78 0x63416431317064a961a963b88653a48291726172a8326532a6b076b071b097a072a032a0ba70b37063b843b8a3b782b64296a0b5b1a5b0a5a8538653a253825365b26072b052a0514231ba2176b0a1b0b2a082a072a0ba70b37063703270531063b8a3b753b792a6a2b5a0b5b1a5b0a5867382738073a8538753a6726072b052a051ba21a6b076b0a1b0b2a072a0ba70b370637053703170b3104210
private theorem box30328_20_gram263_checked : box30328_20_gram263.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram261_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram263_run (by decide +kernel)

def box30328_20_gram261 : Tree 12 := .split 108 0x31b7a2b5a0b5b1a5b0a5b052a0514051ba2176b0a1b071b0b2a0ba70b31031b7a2b5a0b5b1a5b0a590a263726072b052a051ba2176b0a1b0b2a072a0ba703170b31031b792a6a8b5a2b5a0b5b1a5b0a5b052a051a1b071b0b2a0b310ba7031703120a2b5a0b5b1a5b0a5b052a051ba21a1b071b0b2a032a0ba70a370a2b5a0b5b1a5b0a5b052a051a1b0b2a0ba70a2b5a0b5b1a5b0a5b052b271a051ba21a6b0a1b071b072a0ba70a0b5b1a5a1726072b052b271a051ba21a1b071b072a0a0b5b0a5b052b271a051a1b071b072a0a072b052b071a0512150 0 7 (58767201607448) box30328_20_gram262 box30328_20_gram263
private theorem box30328_20_gram261_checked : box30328_20_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram260_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram261_run box30328_20_gram261_left_eq box30328_20_gram261_right_eq box30328_20_gram262_checked box30328_20_gram263_checked

private def box30328_20_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram260_right.bind (run row30328Orientation.signs 32 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a051a1b0a8b7a0b5b0a58753b1a2b052a2b1b271a051ba2172a053702150))).map Grid.toRows)
private def box30328_20_gram264_run0 : Option (Grid 12) := box30328_20_gram264_run0Rows.map Grid.ofRows
private theorem box30328_20_gram264_run0_eq : (box30328_20_gram260_right.bind (run row30328Orientation.signs 32 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a051a1b0a8b7a0b5b0a58753b1a2b052a2b1b271a051ba2172a053702150)) = box30328_20_gram264_run0 := by decide +kernel

private def box30328_20_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram264_run0.bind (run row30328Orientation.signs 32 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5))).map Grid.toRows)
private def box30328_20_gram264_run32 : Option (Grid 12) := box30328_20_gram264_run32Rows.map Grid.ofRows
private theorem box30328_20_gram264_run32_eq : (box30328_20_gram264_run0.bind (run row30328Orientation.signs 32 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5)) = box30328_20_gram264_run32 := by decide +kernel

private def box30328_20_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram264_run32.bind (run row30328Orientation.signs 6 0x8073a853875390a263726072))).map Grid.toRows)
private def box30328_20_gram264_run64 : Option (Grid 12) := box30328_20_gram264_run64Rows.map Grid.ofRows
private theorem box30328_20_gram264_run64_eq : (box30328_20_gram264_run32.bind (run row30328Orientation.signs 6 0x8073a853875390a263726072)) = box30328_20_gram264_run64 := by decide +kernel

private theorem box30328_20_gram264_run : box30328_20_gram260_right.bind (run row30328Orientation.signs 70 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a051a1b0a8b7a0b5b0a58753b1a2b052a2b1b271a051ba2172a053702150) = box30328_20_gram264_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a051a1b0a8b7a0b5b0a58753b1a2b052a2b1b271a051ba2172a053702150 box30328_20_gram264_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5 box30328_20_gram264_run32_eq (box30328_20_gram264_run64_eq))

private def box30328_20_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram264_run64 0 0 0 7 (58767201607448) false).map Grid.toRows)
private def box30328_20_gram264_left : Option (Grid 12) := box30328_20_gram264_leftRows.map Grid.ofRows
private theorem box30328_20_gram264_left_eq : splitChild? row30328Orientation.signs box30328_20_gram264_run64 0 0 0 7 (58767201607448) false = box30328_20_gram264_left := by decide +kernel

private def box30328_20_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram264_run64 0 0 0 7 (58767201607448) true).map Grid.toRows)
private def box30328_20_gram264_right : Option (Grid 12) := box30328_20_gram264_rightRows.map Grid.ofRows
private theorem box30328_20_gram264_right_eq : splitChild? row30328Orientation.signs box30328_20_gram264_run64 0 0 0 7 (58767201607448) true = box30328_20_gram264_right := by decide +kernel

private def box30328_20_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram264_left.bind (run row30328Orientation.signs 32 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b692769076a0b5b0a587538653825365b2b3a2b1a271a290a2a172917261726072b052a2b172b1b271a6b076b071b097a082a072a032a0ba70b370a37063705370))).map Grid.toRows)
private def box30328_20_gram265_run0 : Option (Grid 12) := box30328_20_gram265_run0Rows.map Grid.ofRows
private theorem box30328_20_gram265_run0_eq : (box30328_20_gram264_left.bind (run row30328Orientation.signs 32 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b692769076a0b5b0a587538653825365b2b3a2b1a271a290a2a172917261726072b052a2b172b1b271a6b076b071b097a082a072a032a0ba70b370a37063705370)) = box30328_20_gram265_run0 := by decide +kernel

private def box30328_20_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram265_run0.bind (run row30328Orientation.signs 22 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b6))).map Grid.toRows)
private def box30328_20_gram265_run32 : Option (Grid 12) := box30328_20_gram265_run32Rows.map Grid.ofRows
private theorem box30328_20_gram265_run32_eq : (box30328_20_gram265_run0.bind (run row30328Orientation.signs 22 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b6)) = box30328_20_gram265_run32 := by decide +kernel

private theorem box30328_20_gram265_run : box30328_20_gram264_left.bind (run row30328Orientation.signs 54 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b692769076a0b5b0a587538653825365b2b3a2b1a271a290a2a172917261726072b052a2b172b1b271a6b076b071b097a082a072a032a0ba70b370a37063705370) = box30328_20_gram265_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b692769076a0b5b0a587538653825365b2b3a2b1a271a290a2a172917261726072b052a2b172b1b271a6b076b071b097a082a072a032a0ba70b370a37063705370 box30328_20_gram265_run0_eq (box30328_20_gram265_run32_eq)

def box30328_20_gram265 : Tree 12 := .close 54 0x619491849872917281726172873272b19271643176b071b097a0b2a072a03270317021ba61a963b831b782b692769076a0b5b0a587538653825365b2b3a2b1a271a290a2a172917261726072b052a2b172b1b271a6b076b071b097a082a072a032a0ba70b370a37063705370
private theorem box30328_20_gram265_checked : box30328_20_gram265.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram264_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram265_run (by decide +kernel)

private def box30328_20_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram264_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram266_run0 : Option (Grid 12) := box30328_20_gram266_run0Rows.map Grid.ofRows
private theorem box30328_20_gram266_run0_eq : (box30328_20_gram264_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram266_run0 := by decide +kernel

private theorem box30328_20_gram266_run : box30328_20_gram264_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram266_run0 :=
  box30328_20_gram266_run0_eq

def box30328_20_gram266 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram266_checked : box30328_20_gram266.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram264_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram266_run (by decide +kernel)

def box30328_20_gram264 : Tree 12 := .split 70 0x8073a853875390a26372607272a032a0a370531082b692a6a2b5a0b5b052a051ba21a6b0a1b0b2a03120b052a051a1b0b2a032a0a370a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a051a1b0a8b7a0b5b0a58753b1a2b052a2b1b271a051ba2172a053702150 0 7 (58767201607448) box30328_20_gram265 box30328_20_gram266
private theorem box30328_20_gram264_checked : box30328_20_gram264.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram260_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram264_run box30328_20_gram264_left_eq box30328_20_gram264_right_eq box30328_20_gram265_checked box30328_20_gram266_checked

def box30328_20_gram260 : Tree 12 := .split 11 0x72b571a5a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (173305477418108) box30328_20_gram261 box30328_20_gram264
private theorem box30328_20_gram260_checked : box30328_20_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram259_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram260_run box30328_20_gram260_left_eq box30328_20_gram260_right_eq box30328_20_gram261_checked box30328_20_gram264_checked

private def box30328_20_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram259_right.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b571a5a0726072b052b271b071a051a1b071b072a0712072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram267_run0 : Option (Grid 12) := box30328_20_gram267_run0Rows.map Grid.ofRows
private theorem box30328_20_gram267_run0_eq : (box30328_20_gram259_right.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b571a5a0726072b052b271b071a051a1b071b072a0712072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_20_gram267_run0 := by decide +kernel

private def box30328_20_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_run0.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b5))).map Grid.toRows)
private def box30328_20_gram267_run32 : Option (Grid 12) := box30328_20_gram267_run32Rows.map Grid.ofRows
private theorem box30328_20_gram267_run32_eq : (box30328_20_gram267_run0.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b5)) = box30328_20_gram267_run32 := by decide +kernel

private def box30328_20_gram267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_run32.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071))).map Grid.toRows)
private def box30328_20_gram267_run64 : Option (Grid 12) := box30328_20_gram267_run64Rows.map Grid.ofRows
private theorem box30328_20_gram267_run64_eq : (box30328_20_gram267_run32.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071)) = box30328_20_gram267_run64 := by decide +kernel

private def box30328_20_gram267_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_run64.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0))).map Grid.toRows)
private def box30328_20_gram267_run96 : Option (Grid 12) := box30328_20_gram267_run96Rows.map Grid.ofRows
private theorem box30328_20_gram267_run96_eq : (box30328_20_gram267_run64.bind (run row30328Orientation.signs 32 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0)) = box30328_20_gram267_run96 := by decide +kernel

private def box30328_20_gram267_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_run96.bind (run row30328Orientation.signs 26 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b8))).map Grid.toRows)
private def box30328_20_gram267_run128 : Option (Grid 12) := box30328_20_gram267_run128Rows.map Grid.ofRows
private theorem box30328_20_gram267_run128_eq : (box30328_20_gram267_run96.bind (run row30328Orientation.signs 26 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b8)) = box30328_20_gram267_run128 := by decide +kernel

private theorem box30328_20_gram267_run : box30328_20_gram259_right.bind (run row30328Orientation.signs 154 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b571a5a0726072b052b271b071a051a1b071b072a0712072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_20_gram267_run128 :=
  run_from_eq row30328Orientation.signs 32 122 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b571a5a0726072b052b271b071a051a1b071b072a0712072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_20_gram267_run0_eq (run_from_eq row30328Orientation.signs 32 90 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b5 box30328_20_gram267_run32_eq (run_from_eq row30328Orientation.signs 32 58 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071 box30328_20_gram267_run64_eq (run_from_eq row30328Orientation.signs 32 26 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0 box30328_20_gram267_run96_eq (box30328_20_gram267_run128_eq))))

private def box30328_20_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram267_run128 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram267_left : Option (Grid 12) := box30328_20_gram267_leftRows.map Grid.ofRows
private theorem box30328_20_gram267_left_eq : splitChild? row30328Orientation.signs box30328_20_gram267_run128 0 0 0 5 (173305477418108) false = box30328_20_gram267_left := by decide +kernel

private def box30328_20_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram267_run128 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram267_right : Option (Grid 12) := box30328_20_gram267_rightRows.map Grid.ofRows
private theorem box30328_20_gram267_right_eq : splitChild? row30328Orientation.signs box30328_20_gram267_run128 0 0 0 5 (173305477418108) true = box30328_20_gram267_right := by decide +kernel

private def box30328_20_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_left.bind (run row30328Orientation.signs 17 0x6194918498729172817261728732643187b071b097a072a032a0a270316021508730))).map Grid.toRows)
private def box30328_20_gram268_run0 : Option (Grid 12) := box30328_20_gram268_run0Rows.map Grid.ofRows
private theorem box30328_20_gram268_run0_eq : (box30328_20_gram267_left.bind (run row30328Orientation.signs 17 0x6194918498729172817261728732643187b071b097a072a032a0a270316021508730)) = box30328_20_gram268_run0 := by decide +kernel

private theorem box30328_20_gram268_run : box30328_20_gram267_left.bind (run row30328Orientation.signs 17 0x6194918498729172817261728732643187b071b097a072a032a0a270316021508730) = box30328_20_gram268_run0 :=
  box30328_20_gram268_run0_eq

def box30328_20_gram268 : Tree 12 := .close 17 0x6194918498729172817261728732643187b071b097a072a032a0a270316021508730
private theorem box30328_20_gram268_checked : box30328_20_gram268.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram267_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram268_run (by decide +kernel)

private def box30328_20_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram267_right.bind (run row30328Orientation.signs 12 0x6194918498729172817261728732643197a0316021508730))).map Grid.toRows)
private def box30328_20_gram269_run0 : Option (Grid 12) := box30328_20_gram269_run0Rows.map Grid.ofRows
private theorem box30328_20_gram269_run0_eq : (box30328_20_gram267_right.bind (run row30328Orientation.signs 12 0x6194918498729172817261728732643197a0316021508730)) = box30328_20_gram269_run0 := by decide +kernel

private theorem box30328_20_gram269_run : box30328_20_gram267_right.bind (run row30328Orientation.signs 12 0x6194918498729172817261728732643197a0316021508730) = box30328_20_gram269_run0 :=
  box30328_20_gram269_run0_eq

def box30328_20_gram269 : Tree 12 := .close 12 0x6194918498729172817261728732643197a0316021508730
private theorem box30328_20_gram269_checked : box30328_20_gram269.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram267_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram269_run (by decide +kernel)

def box30328_20_gram267 : Tree 12 := .split 154 0x61a963b843b882b680b692a6865390a2a672a37291726172a07290726532a051a6b0a1b097a0b2a072a032a06370b310531063b853b78653a372a0729072607297a072a032a0b370a270b1703170b310531063b853b731b7867390a2b31063b831b792a6876586736572a372b052b071a051a6b0a1b071b0b2a072a032a0b3706370a270b1703170b3108765a6726572a3723172a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0a370a270b17031706372a072b052b071a051a1b071b0b2a072a03270b170a072b052b071a051a1b071b0b2a072a02170652072b571a5a0726072b052b271b071a051a1b071b072a0712072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a05172a0712072b5a1b5a0b5b2a5ba75 0 5 (173305477418108) box30328_20_gram268 box30328_20_gram269
private theorem box30328_20_gram267_checked : box30328_20_gram267.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram259_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram267_run box30328_20_gram267_left_eq box30328_20_gram267_right_eq box30328_20_gram268_checked box30328_20_gram269_checked

def box30328_20_gram259 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram260 box30328_20_gram267
private theorem box30328_20_gram259_checked : box30328_20_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram255_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram259_run box30328_20_gram259_left_eq box30328_20_gram259_right_eq box30328_20_gram260_checked box30328_20_gram267_checked

def box30328_20_gram255 : Tree 12 := .split 5 0x6120a0b5b052a0512150 0 7 (47313374026382) box30328_20_gram256 box30328_20_gram259
theorem box30328_20_gram255_checked : box30328_20_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram254_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram255_run box30328_20_gram255_left_eq box30328_20_gram255_right_eq box30328_20_gram256_checked box30328_20_gram259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
