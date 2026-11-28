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
private def box30328_20_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram281_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_20_gram282_run0 : Option (Grid 12) := box30328_20_gram282_run0Rows.map Grid.ofRows
private theorem box30328_20_gram282_run0_eq : (box30328_20_gram281_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_20_gram282_run0 := by decide +kernel

private theorem box30328_20_gram282_run : box30328_20_gram281_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_20_gram282_run0 :=
  box30328_20_gram282_run0_eq

private def box30328_20_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram282_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
private def box30328_20_gram282_left : Option (Grid 12) := box30328_20_gram282_leftRows.map Grid.ofRows
private theorem box30328_20_gram282_left_eq : splitChild? row30328Orientation.signs box30328_20_gram282_run0 0 0 0 7 (47313374026382) false = box30328_20_gram282_left := by decide +kernel

private def box30328_20_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram282_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
private def box30328_20_gram282_right : Option (Grid 12) := box30328_20_gram282_rightRows.map Grid.ofRows
private theorem box30328_20_gram282_right_eq : splitChild? row30328Orientation.signs box30328_20_gram282_run0 0 0 0 7 (47313374026382) true = box30328_20_gram282_right := by decide +kernel

private def box30328_20_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram282_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_20_gram283_run0 : Option (Grid 12) := box30328_20_gram283_run0Rows.map Grid.ofRows
private theorem box30328_20_gram283_run0_eq : (box30328_20_gram282_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_20_gram283_run0 := by decide +kernel

private theorem box30328_20_gram283_run : box30328_20_gram282_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_20_gram283_run0 :=
  box30328_20_gram283_run0_eq

private def box30328_20_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram283_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram283_left : Option (Grid 12) := box30328_20_gram283_leftRows.map Grid.ofRows
private theorem box30328_20_gram283_left_eq : splitChild? row30328Orientation.signs box30328_20_gram283_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram283_left := by decide +kernel

private def box30328_20_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram283_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram283_right : Option (Grid 12) := box30328_20_gram283_rightRows.map Grid.ofRows
private theorem box30328_20_gram283_right_eq : splitChild? row30328Orientation.signs box30328_20_gram283_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram283_right := by decide +kernel

private def box30328_20_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram283_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram284_run0 : Option (Grid 12) := box30328_20_gram284_run0Rows.map Grid.ofRows
private theorem box30328_20_gram284_run0_eq : (box30328_20_gram283_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_20_gram284_run0 := by decide +kernel

private theorem box30328_20_gram284_run : box30328_20_gram283_left.bind (run row30328Orientation.signs 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75) = box30328_20_gram284_run0 :=
  box30328_20_gram284_run0_eq

def box30328_20_gram284 : Tree 12 := .close 13 0x50212170725072b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_20_gram284_checked : box30328_20_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram283_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram284_run (by decide +kernel)

private def box30328_20_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram283_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram285_run0 : Option (Grid 12) := box30328_20_gram285_run0Rows.map Grid.ofRows
private theorem box30328_20_gram285_run0_eq : (box30328_20_gram283_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75)) = box30328_20_gram285_run0 := by decide +kernel

private theorem box30328_20_gram285_run : box30328_20_gram283_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75) = box30328_20_gram285_run0 :=
  box30328_20_gram285_run0_eq

def box30328_20_gram285 : Tree 12 := .close 7 0x50212170725072b5b2a571a5ba75
private theorem box30328_20_gram285_checked : box30328_20_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram285_run (by decide +kernel)

def box30328_20_gram283 : Tree 12 := .split 2 0x72a07120 5 7 (-144259190227577) box30328_20_gram284 box30328_20_gram285
private theorem box30328_20_gram283_checked : box30328_20_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram282_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram283_run box30328_20_gram283_left_eq box30328_20_gram283_right_eq box30328_20_gram284_checked box30328_20_gram285_checked

private theorem box30328_20_gram286_run : box30328_20_gram282_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram282_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram282_right

private def box30328_20_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram282_right 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram286_left : Option (Grid 12) := box30328_20_gram286_leftRows.map Grid.ofRows
private theorem box30328_20_gram286_left_eq : splitChild? row30328Orientation.signs box30328_20_gram282_right 0 0 5 7 (-144259190227577) false = box30328_20_gram286_left := by decide +kernel

private def box30328_20_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram282_right 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram286_right : Option (Grid 12) := box30328_20_gram286_rightRows.map Grid.ofRows
private theorem box30328_20_gram286_right_eq : splitChild? row30328Orientation.signs box30328_20_gram282_right 0 0 5 7 (-144259190227577) true = box30328_20_gram286_right := by decide +kernel

private def box30328_20_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram286_left.bind (run row30328Orientation.signs 32 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b571a5a072b052b271b071a051a1b071b0721072b571a5a672a172a072b052b271b0717120721072b571a5a172b271721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram287_run0 : Option (Grid 12) := box30328_20_gram287_run0Rows.map Grid.ofRows
private theorem box30328_20_gram287_run0_eq : (box30328_20_gram286_left.bind (run row30328Orientation.signs 32 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b571a5a072b052b271b071a051a1b071b0721072b571a5a672a172a072b052b271b0717120721072b571a5a172b271721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_20_gram287_run0 := by decide +kernel

private def box30328_20_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram287_run0.bind (run row30328Orientation.signs 32 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b5))).map Grid.toRows)
private def box30328_20_gram287_run32 : Option (Grid 12) := box30328_20_gram287_run32Rows.map Grid.ofRows
private theorem box30328_20_gram287_run32_eq : (box30328_20_gram287_run0.bind (run row30328Orientation.signs 32 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b5)) = box30328_20_gram287_run32 := by decide +kernel

private def box30328_20_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram287_run32.bind (run row30328Orientation.signs 17 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051))).map Grid.toRows)
private def box30328_20_gram287_run64 : Option (Grid 12) := box30328_20_gram287_run64Rows.map Grid.ofRows
private theorem box30328_20_gram287_run64_eq : (box30328_20_gram287_run32.bind (run row30328Orientation.signs 17 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051)) = box30328_20_gram287_run64 := by decide +kernel

private theorem box30328_20_gram287_run : box30328_20_gram286_left.bind (run row30328Orientation.signs 81 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b571a5a072b052b271b071a051a1b071b0721072b571a5a672a172a072b052b271b0717120721072b571a5a172b271721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_20_gram287_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b571a5a072b052b271b071a051a1b071b0721072b571a5a672a172a072b052b271b0717120721072b571a5a172b271721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_20_gram287_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b5 box30328_20_gram287_run32_eq (box30328_20_gram287_run64_eq))

def box30328_20_gram287 : Tree 12 := .close 81 0x762172a0a270217071607630613061a963b831b7867370a2a672a17291726072a051a6b0a1b071b072a0ba70b3706370b310a2b5b1a5876597a265726372a1723172a0726072b052b271b071a051a1b071b072a0a2703270b1702170721092a672b571a5a072b052b271b071a051a1b071b0721072b571a5a672a172a072b052b271b0717120721072b571a5a172b271721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_20_gram287_checked : box30328_20_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram286_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram287_run (by decide +kernel)

private def box30328_20_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram286_right.bind (run row30328Orientation.signs 21 0x21707250715072b571a5a172b2717120721072b571a5b2a77210a1b771a572a0712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram288_run0 : Option (Grid 12) := box30328_20_gram288_run0Rows.map Grid.ofRows
private theorem box30328_20_gram288_run0_eq : (box30328_20_gram286_right.bind (run row30328Orientation.signs 21 0x21707250715072b571a5a172b2717120721072b571a5b2a77210a1b771a572a0712072b5a1b5b2a5ba75)) = box30328_20_gram288_run0 := by decide +kernel

private theorem box30328_20_gram288_run : box30328_20_gram286_right.bind (run row30328Orientation.signs 21 0x21707250715072b571a5a172b2717120721072b571a5b2a77210a1b771a572a0712072b5a1b5b2a5ba75) = box30328_20_gram288_run0 :=
  box30328_20_gram288_run0_eq

def box30328_20_gram288 : Tree 12 := .close 21 0x21707250715072b571a5a172b2717120721072b571a5b2a77210a1b771a572a0712072b5a1b5b2a5ba75
private theorem box30328_20_gram288_checked : box30328_20_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram286_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram288_run (by decide +kernel)

def box30328_20_gram286 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram287 box30328_20_gram288
private theorem box30328_20_gram286_checked : box30328_20_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram282_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram286_run box30328_20_gram286_left_eq box30328_20_gram286_right_eq box30328_20_gram287_checked box30328_20_gram288_checked

def box30328_20_gram282 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (47313374026382) box30328_20_gram283 box30328_20_gram286
theorem box30328_20_gram282_checked : box30328_20_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram281_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram282_run box30328_20_gram282_left_eq box30328_20_gram282_right_eq box30328_20_gram283_checked box30328_20_gram286_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
