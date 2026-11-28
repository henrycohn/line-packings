module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_0_gram117_run : box30328_0_gram116_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram116_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram116_left

private def box30328_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram116_left 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram117_left : Option (Grid 12) := box30328_0_gram117_leftRows.map Grid.ofRows
private theorem box30328_0_gram117_left_eq : splitChild? row30328Orientation.signs box30328_0_gram116_left 0 0 5 7 (-157600471973857) false = box30328_0_gram117_left := by decide +kernel

private def box30328_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram116_left 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram117_right : Option (Grid 12) := box30328_0_gram117_rightRows.map Grid.ofRows
private theorem box30328_0_gram117_right_eq : splitChild? row30328Orientation.signs box30328_0_gram116_left 0 0 5 7 (-157600471973857) true = box30328_0_gram117_right := by decide +kernel

private def box30328_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram117_left.bind (run row30328Orientation.signs 7 0x6120a072607272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram118_run0 : Option (Grid 12) := box30328_0_gram118_run0Rows.map Grid.ofRows
private theorem box30328_0_gram118_run0_eq : (box30328_0_gram117_left.bind (run row30328Orientation.signs 7 0x6120a072607272b5a1b5b2a5ba75)) = box30328_0_gram118_run0 := by decide +kernel

private theorem box30328_0_gram118_run : box30328_0_gram117_left.bind (run row30328Orientation.signs 7 0x6120a072607272b5a1b5b2a5ba75) = box30328_0_gram118_run0 :=
  box30328_0_gram118_run0_eq

private def box30328_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram118_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram118_left : Option (Grid 12) := box30328_0_gram118_leftRows.map Grid.ofRows
private theorem box30328_0_gram118_left_eq : splitChild? row30328Orientation.signs box30328_0_gram118_run0 0 0 0 5 (180177260714721) false = box30328_0_gram118_left := by decide +kernel

private def box30328_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram118_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram118_right : Option (Grid 12) := box30328_0_gram118_rightRows.map Grid.ofRows
private theorem box30328_0_gram118_right_eq : splitChild? row30328Orientation.signs box30328_0_gram118_run0 0 0 0 5 (180177260714721) true = box30328_0_gram118_right := by decide +kernel

private def box30328_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram118_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072b052b271a051ba21a1b072a0712092a672b571a5b0a5a072b052b271a051a1b072a0712072b5b0a5a672a072b052b27172a0712072b571a5a1b2b2a1a0512150))).map Grid.toRows)
private def box30328_0_gram119_run0 : Option (Grid 12) := box30328_0_gram119_run0Rows.map Grid.ofRows
private theorem box30328_0_gram119_run0_eq : (box30328_0_gram118_left.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072b052b271a051ba21a1b072a0712092a672b571a5b0a5a072b052b271a051a1b072a0712072b5b0a5a672a072b052b27172a0712072b571a5a1b2b2a1a0512150)) = box30328_0_gram119_run0 := by decide +kernel

private def box30328_0_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram119_run0.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072))).map Grid.toRows)
private def box30328_0_gram119_run32 : Option (Grid 12) := box30328_0_gram119_run32Rows.map Grid.ofRows
private theorem box30328_0_gram119_run32_eq : (box30328_0_gram119_run0.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072)) = box30328_0_gram119_run32 := by decide +kernel

private def box30328_0_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram119_run32.bind (run row30328Orientation.signs 10 0x61a9917697a2a67291726172a2b1a6b076b0a1b0))).map Grid.toRows)
private def box30328_0_gram119_run64 : Option (Grid 12) := box30328_0_gram119_run64Rows.map Grid.ofRows
private theorem box30328_0_gram119_run64_eq : (box30328_0_gram119_run32.bind (run row30328Orientation.signs 10 0x61a9917697a2a67291726172a2b1a6b076b0a1b0)) = box30328_0_gram119_run64 := by decide +kernel

private theorem box30328_0_gram119_run : box30328_0_gram118_left.bind (run row30328Orientation.signs 74 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072b052b271a051ba21a1b072a0712092a672b571a5b0a5a072b052b271a051a1b072a0712072b5b0a5a672a072b052b27172a0712072b571a5a1b2b2a1a0512150) = box30328_0_gram119_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072b052b271a051ba21a1b072a0712092a672b571a5b0a5a072b052b271a051a1b072a0712072b5b0a5a672a072b052b27172a0712072b571a5a1b2b2a1a0512150 box30328_0_gram119_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072 box30328_0_gram119_run32_eq (box30328_0_gram119_run64_eq))

def box30328_0_gram119 : Tree 12 := .close 74 0x61a9917697a2a67291726172a2b1a6b076b0a1b071b0b2a072a0ba70a270b17021ba61a992a671a570a2a672a1729172a0726072b052b271b071a051a1b071b072a0ba70a6707120b0a772b571a597a2a0726072b052b271a051ba21a1b072a0712092a672b571a5b0a5a072b052b271a051a1b072a0712072b5b0a5a672a072b052b27172a0712072b571a5a1b2b2a1a0512150
private theorem box30328_0_gram119_checked : box30328_0_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram119_run (by decide +kernel)

private def box30328_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram118_right.bind (run row30328Orientation.signs 12 0x92a6a0b571a5b0a5a672a051ba2172b5a1b2b052b2a12150))).map Grid.toRows)
private def box30328_0_gram120_run0 : Option (Grid 12) := box30328_0_gram120_run0Rows.map Grid.ofRows
private theorem box30328_0_gram120_run0_eq : (box30328_0_gram118_right.bind (run row30328Orientation.signs 12 0x92a6a0b571a5b0a5a672a051ba2172b5a1b2b052b2a12150)) = box30328_0_gram120_run0 := by decide +kernel

private theorem box30328_0_gram120_run : box30328_0_gram118_right.bind (run row30328Orientation.signs 12 0x92a6a0b571a5b0a5a672a051ba2172b5a1b2b052b2a12150) = box30328_0_gram120_run0 :=
  box30328_0_gram120_run0_eq

private def box30328_0_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram120_run0 0 0 0 7 (37405218451168) false).map Grid.toRows)
private def box30328_0_gram120_left : Option (Grid 12) := box30328_0_gram120_leftRows.map Grid.ofRows
private theorem box30328_0_gram120_left_eq : splitChild? row30328Orientation.signs box30328_0_gram120_run0 0 0 0 7 (37405218451168) false = box30328_0_gram120_left := by decide +kernel

private def box30328_0_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram120_run0 0 0 0 7 (37405218451168) true).map Grid.toRows)
private def box30328_0_gram120_right : Option (Grid 12) := box30328_0_gram120_rightRows.map Grid.ofRows
private theorem box30328_0_gram120_right_eq : splitChild? row30328Orientation.signs box30328_0_gram120_run0 0 0 0 7 (37405218451168) true = box30328_0_gram120_right := by decide +kernel

private def box30328_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram120_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b072a0a670217072b571a597a26072b052b271b071a051a1b072a0b0a771a5b052b271a051a1b0712072b5a072b052b27172a07120))).map Grid.toRows)
private def box30328_0_gram121_run0 : Option (Grid 12) := box30328_0_gram121_run0Rows.map Grid.ofRows
private theorem box30328_0_gram121_run0_eq : (box30328_0_gram120_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617272b1b27171b072a0a670217072b571a597a26072b052b271b071a051a1b072a0b0a771a5b052b271a051a1b0712072b5a072b052b27172a07120)) = box30328_0_gram121_run0 := by decide +kernel

private def box30328_0_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram121_run0.bind (run row30328Orientation.signs 2 0x61a9a672))).map Grid.toRows)
private def box30328_0_gram121_run32 : Option (Grid 12) := box30328_0_gram121_run32Rows.map Grid.ofRows
private theorem box30328_0_gram121_run32_eq : (box30328_0_gram121_run0.bind (run row30328Orientation.signs 2 0x61a9a672)) = box30328_0_gram121_run32 := by decide +kernel

private theorem box30328_0_gram121_run : box30328_0_gram120_left.bind (run row30328Orientation.signs 34 0x61a9a672a1729172617272b1b27171b072a0a670217072b571a597a26072b052b271b071a051a1b072a0b0a771a5b052b271a051a1b0712072b5a072b052b27172a07120) = box30328_0_gram121_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x61a9a672a1729172617272b1b27171b072a0a670217072b571a597a26072b052b271b071a051a1b072a0b0a771a5b052b271a051a1b0712072b5a072b052b27172a07120 box30328_0_gram121_run0_eq (box30328_0_gram121_run32_eq)

def box30328_0_gram121 : Tree 12 := .close 34 0x61a9a672a1729172617272b1b27171b072a0a670217072b571a597a26072b052b271b071a051a1b072a0b0a771a5b052b271a051a1b0712072b5a072b052b27172a07120
private theorem box30328_0_gram121_checked : box30328_0_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram120_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram121_run (by decide +kernel)

private theorem box30328_0_gram122_run : box30328_0_gram120_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram120_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram120_right

private def box30328_0_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram120_right 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram122_left : Option (Grid 12) := box30328_0_gram122_leftRows.map Grid.ofRows
private theorem box30328_0_gram122_left_eq : splitChild? row30328Orientation.signs box30328_0_gram120_right 0 0 5 7 (-180786536532919) false = box30328_0_gram122_left := by decide +kernel

private def box30328_0_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram120_right 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram122_right : Option (Grid 12) := box30328_0_gram122_rightRows.map Grid.ofRows
private theorem box30328_0_gram122_right_eq : splitChild? row30328Orientation.signs box30328_0_gram120_right 0 0 5 7 (-180786536532919) true = box30328_0_gram122_right := by decide +kernel

private def box30328_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram122_left.bind (run row30328Orientation.signs 32 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271b071a6b0a1b071b072b571a597a2b1a2b0a2a1726172a0726072a2b172b1a0b1b271b0717120721021ba92a672b571a5ba75a672a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_0_gram123_run0 : Option (Grid 12) := box30328_0_gram123_run0Rows.map Grid.ofRows
private theorem box30328_0_gram123_run0_eq : (box30328_0_gram122_left.bind (run row30328Orientation.signs 32 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271b071a6b0a1b071b072b571a597a2b1a2b0a2a1726172a0726072a2b172b1a0b1b271b0717120721021ba92a672b571a5ba75a672a172b05272b1b27172507150)) = box30328_0_gram123_run0 := by decide +kernel

private def box30328_0_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram123_run0.bind (run row30328Orientation.signs 18 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271))).map Grid.toRows)
private def box30328_0_gram123_run32 : Option (Grid 12) := box30328_0_gram123_run32Rows.map Grid.ofRows
private theorem box30328_0_gram123_run32_eq : (box30328_0_gram123_run0.bind (run row30328Orientation.signs 18 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271)) = box30328_0_gram123_run32 := by decide +kernel

private theorem box30328_0_gram123_run : box30328_0_gram122_left.bind (run row30328Orientation.signs 50 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271b071a6b0a1b071b072b571a597a2b1a2b0a2a1726172a0726072a2b172b1a0b1b271b0717120721021ba92a672b571a5ba75a672a172b05272b1b27172507150) = box30328_0_gram123_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271b071a6b0a1b071b072b571a597a2b1a2b0a2a1726172a0726072a2b172b1a0b1b271b0717120721021ba92a672b571a5ba75a672a172b05272b1b27172507150 box30328_0_gram123_run0_eq (box30328_0_gram123_run32_eq)

def box30328_0_gram123 : Tree 12 := .close 50 0x762176b072a0a2706170716021ba61a971a2b0a2a672a17291726072a2b172b1a0b1b271b071a6b0a1b071b072b571a597a2b1a2b0a2a1726172a0726072a2b172b1a0b1b271b0717120721021ba92a672b571a5ba75a672a172b05272b1b27172507150
private theorem box30328_0_gram123_checked : box30328_0_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram123_run (by decide +kernel)

private def box30328_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram122_right.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172617260727152a2b1b2717251a1b02170712021ba92a672b571a597a2a672a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_0_gram124_run0 : Option (Grid 12) := box30328_0_gram124_run0Rows.map Grid.ofRows
private theorem box30328_0_gram124_run0_eq : (box30328_0_gram122_right.bind (run row30328Orientation.signs 32 0x761061a971a2a672a1729172617260727152a2b1b2717251a1b02170712021ba92a672b571a597a2a672a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75)) = box30328_0_gram124_run0 := by decide +kernel

private def box30328_0_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram124_run0.bind (run row30328Orientation.signs 2 0x761061a9))).map Grid.toRows)
private def box30328_0_gram124_run32 : Option (Grid 12) := box30328_0_gram124_run32Rows.map Grid.ofRows
private theorem box30328_0_gram124_run32_eq : (box30328_0_gram124_run0.bind (run row30328Orientation.signs 2 0x761061a9)) = box30328_0_gram124_run32 := by decide +kernel

private theorem box30328_0_gram124_run : box30328_0_gram122_right.bind (run row30328Orientation.signs 34 0x761061a971a2a672a1729172617260727152a2b1b2717251a1b02170712021ba92a672b571a597a2a672a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75) = box30328_0_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x761061a971a2a672a1729172617260727152a2b1b2717251a1b02170712021ba92a672b571a597a2a672a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75 box30328_0_gram124_run0_eq (box30328_0_gram124_run32_eq)

def box30328_0_gram124 : Tree 12 := .close 34 0x761061a971a2a672a1729172617260727152a2b1b2717251a1b02170712021ba92a672b571a597a2a672a172a072b052b271b0717120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_0_gram124_checked : box30328_0_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram124_run (by decide +kernel)

def box30328_0_gram122 : Tree 12 := .split 0 0x0 5 7 (-180786536532919) box30328_0_gram123 box30328_0_gram124
private theorem box30328_0_gram122_checked : box30328_0_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram120_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram122_run box30328_0_gram122_left_eq box30328_0_gram122_right_eq box30328_0_gram123_checked box30328_0_gram124_checked

def box30328_0_gram120 : Tree 12 := .split 12 0x92a6a0b571a5b0a5a672a051ba2172b5a1b2b052b2a12150 0 7 (37405218451168) box30328_0_gram121 box30328_0_gram122
private theorem box30328_0_gram120_checked : box30328_0_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram118_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram120_run box30328_0_gram120_left_eq box30328_0_gram120_right_eq box30328_0_gram121_checked box30328_0_gram122_checked

def box30328_0_gram118 : Tree 12 := .split 7 0x6120a072607272b5a1b5b2a5ba75 0 5 (180177260714721) box30328_0_gram119 box30328_0_gram120
private theorem box30328_0_gram118_checked : box30328_0_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram117_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram118_run box30328_0_gram118_left_eq box30328_0_gram118_right_eq box30328_0_gram119_checked box30328_0_gram120_checked

private def box30328_0_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram117_right.bind (run row30328Orientation.signs 2 0x72a5ba75))).map Grid.toRows)
private def box30328_0_gram125_run0 : Option (Grid 12) := box30328_0_gram125_run0Rows.map Grid.ofRows
private theorem box30328_0_gram125_run0_eq : (box30328_0_gram117_right.bind (run row30328Orientation.signs 2 0x72a5ba75)) = box30328_0_gram125_run0 := by decide +kernel

private theorem box30328_0_gram125_run : box30328_0_gram117_right.bind (run row30328Orientation.signs 2 0x72a5ba75) = box30328_0_gram125_run0 :=
  box30328_0_gram125_run0_eq

private def box30328_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram125_run0 0 0 0 5 (180177260714721) false).map Grid.toRows)
private def box30328_0_gram125_left : Option (Grid 12) := box30328_0_gram125_leftRows.map Grid.ofRows
private theorem box30328_0_gram125_left_eq : splitChild? row30328Orientation.signs box30328_0_gram125_run0 0 0 0 5 (180177260714721) false = box30328_0_gram125_left := by decide +kernel

private def box30328_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram125_run0 0 0 0 5 (180177260714721) true).map Grid.toRows)
private def box30328_0_gram125_right : Option (Grid 12) := box30328_0_gram125_rightRows.map Grid.ofRows
private theorem box30328_0_gram125_right_eq : splitChild? row30328Orientation.signs box30328_0_gram125_run0 0 0 0 5 (180177260714721) true = box30328_0_gram125_right := by decide +kernel

private def box30328_0_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram125_left.bind (run row30328Orientation.signs 25 0x21707250715072b570b571a5a172b052b271b07171207210b0a772b571a5a172b27172a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_0_gram126_run0 : Option (Grid 12) := box30328_0_gram126_run0Rows.map Grid.ofRows
private theorem box30328_0_gram126_run0_eq : (box30328_0_gram125_left.bind (run row30328Orientation.signs 25 0x21707250715072b570b571a5a172b052b271b07171207210b0a772b571a5a172b27172a0a051712072b571a5a152b2512150)) = box30328_0_gram126_run0 := by decide +kernel

private theorem box30328_0_gram126_run : box30328_0_gram125_left.bind (run row30328Orientation.signs 25 0x21707250715072b570b571a5a172b052b271b07171207210b0a772b571a5a172b27172a0a051712072b571a5a152b2512150) = box30328_0_gram126_run0 :=
  box30328_0_gram126_run0_eq

def box30328_0_gram126 : Tree 12 := .close 25 0x21707250715072b570b571a5a172b052b271b07171207210b0a772b571a5a172b27172a0a051712072b571a5a152b2512150
private theorem box30328_0_gram126_checked : box30328_0_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram126_run (by decide +kernel)

private def box30328_0_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram125_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_0_gram127_run0 : Option (Grid 12) := box30328_0_gram127_run0Rows.map Grid.ofRows
private theorem box30328_0_gram127_run0_eq : (box30328_0_gram125_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150)) = box30328_0_gram127_run0 := by decide +kernel

private theorem box30328_0_gram127_run : box30328_0_gram125_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150) = box30328_0_gram127_run0 :=
  box30328_0_gram127_run0_eq

private def box30328_0_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram127_run0 0 0 0 7 (37405218451168) false).map Grid.toRows)
private def box30328_0_gram127_left : Option (Grid 12) := box30328_0_gram127_leftRows.map Grid.ofRows
private theorem box30328_0_gram127_left_eq : splitChild? row30328Orientation.signs box30328_0_gram127_run0 0 0 0 7 (37405218451168) false = box30328_0_gram127_left := by decide +kernel

private def box30328_0_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram127_run0 0 0 0 7 (37405218451168) true).map Grid.toRows)
private def box30328_0_gram127_right : Option (Grid 12) := box30328_0_gram127_rightRows.map Grid.ofRows
private theorem box30328_0_gram127_right_eq : splitChild? row30328Orientation.signs box30328_0_gram127_run0 0 0 0 7 (37405218451168) true = box30328_0_gram127_right := by decide +kernel

private def box30328_0_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram127_left.bind (run row30328Orientation.signs 12 0x5021217072507150752072b571a5a172b27172a021707120))).map Grid.toRows)
private def box30328_0_gram128_run0 : Option (Grid 12) := box30328_0_gram128_run0Rows.map Grid.ofRows
private theorem box30328_0_gram128_run0_eq : (box30328_0_gram127_left.bind (run row30328Orientation.signs 12 0x5021217072507150752072b571a5a172b27172a021707120)) = box30328_0_gram128_run0 := by decide +kernel

private theorem box30328_0_gram128_run : box30328_0_gram127_left.bind (run row30328Orientation.signs 12 0x5021217072507150752072b571a5a172b27172a021707120) = box30328_0_gram128_run0 :=
  box30328_0_gram128_run0_eq

def box30328_0_gram128 : Tree 12 := .close 12 0x5021217072507150752072b571a5a172b27172a021707120
private theorem box30328_0_gram128_checked : box30328_0_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram128_run (by decide +kernel)

private theorem box30328_0_gram129_run : box30328_0_gram127_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram127_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram127_right

private def box30328_0_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram127_right 0 0 5 7 (-134414407414795) false).map Grid.toRows)
private def box30328_0_gram129_left : Option (Grid 12) := box30328_0_gram129_leftRows.map Grid.ofRows
private theorem box30328_0_gram129_left_eq : splitChild? row30328Orientation.signs box30328_0_gram127_right 0 0 5 7 (-134414407414795) false = box30328_0_gram129_left := by decide +kernel

private def box30328_0_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram127_right 0 0 5 7 (-134414407414795) true).map Grid.toRows)
private def box30328_0_gram129_right : Option (Grid 12) := box30328_0_gram129_rightRows.map Grid.ofRows
private theorem box30328_0_gram129_right_eq : splitChild? row30328Orientation.signs box30328_0_gram127_right 0 0 5 7 (-134414407414795) true = box30328_0_gram129_right := by decide +kernel

private def box30328_0_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram129_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a670217072b571a597a26072b052b271a051a1b072a0b052b2a1a0512170712092a672b571a5a1b2a072b2a1b0712170712072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_0_gram130_run0 : Option (Grid 12) := box30328_0_gram130_run0Rows.map Grid.ofRows
private theorem box30328_0_gram130_run0_eq : (box30328_0_gram129_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a670217072b571a597a26072b052b271a051a1b072a0b052b2a1a0512170712092a672b571a5a1b2a072b2a1b0712170712072b571a5b0a5ba75)) = box30328_0_gram130_run0 := by decide +kernel

private def box30328_0_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram130_run0.bind (run row30328Orientation.signs 4 0x61a9a672a1729172))).map Grid.toRows)
private def box30328_0_gram130_run32 : Option (Grid 12) := box30328_0_gram130_run32Rows.map Grid.ofRows
private theorem box30328_0_gram130_run32_eq : (box30328_0_gram130_run0.bind (run row30328Orientation.signs 4 0x61a9a672a1729172)) = box30328_0_gram130_run32 := by decide +kernel

private theorem box30328_0_gram130_run : box30328_0_gram129_left.bind (run row30328Orientation.signs 36 0x61a9a672a1729172617271b072a0a670217072b571a597a26072b052b271a051a1b072a0b052b2a1a0512170712092a672b571a5a1b2a072b2a1b0712170712072b571a5b0a5ba75) = box30328_0_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x61a9a672a1729172617271b072a0a670217072b571a597a26072b052b271a051a1b072a0b052b2a1a0512170712092a672b571a5a1b2a072b2a1b0712170712072b571a5b0a5ba75 box30328_0_gram130_run0_eq (box30328_0_gram130_run32_eq)

def box30328_0_gram130 : Tree 12 := .close 36 0x61a9a672a1729172617271b072a0a670217072b571a597a26072b052b271a051a1b072a0b052b2a1a0512170712092a672b571a5a1b2a072b2a1b0712170712072b571a5b0a5ba75
private theorem box30328_0_gram130_checked : box30328_0_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram130_run (by decide +kernel)

private def box30328_0_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram129_right.bind (run row30328Orientation.signs 15 0x5021217072507150712072b571a5a152b251217071a5a152217072b571a5))).map Grid.toRows)
private def box30328_0_gram131_run0 : Option (Grid 12) := box30328_0_gram131_run0Rows.map Grid.ofRows
private theorem box30328_0_gram131_run0_eq : (box30328_0_gram129_right.bind (run row30328Orientation.signs 15 0x5021217072507150712072b571a5a152b251217071a5a152217072b571a5)) = box30328_0_gram131_run0 := by decide +kernel

private theorem box30328_0_gram131_run : box30328_0_gram129_right.bind (run row30328Orientation.signs 15 0x5021217072507150712072b571a5a152b251217071a5a152217072b571a5) = box30328_0_gram131_run0 :=
  box30328_0_gram131_run0_eq

def box30328_0_gram131 : Tree 12 := .close 15 0x5021217072507150712072b571a5a152b251217071a5a152217072b571a5
private theorem box30328_0_gram131_checked : box30328_0_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram131_run (by decide +kernel)

def box30328_0_gram129 : Tree 12 := .split 0 0x0 5 7 (-134414407414795) box30328_0_gram130 box30328_0_gram131
private theorem box30328_0_gram129_checked : box30328_0_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram129_run box30328_0_gram129_left_eq box30328_0_gram129_right_eq box30328_0_gram130_checked box30328_0_gram131_checked

def box30328_0_gram127 : Tree 12 := .split 8 0x72a0a051612072b571a5a152b2512150 0 7 (37405218451168) box30328_0_gram128 box30328_0_gram129
private theorem box30328_0_gram127_checked : box30328_0_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram127_run box30328_0_gram127_left_eq box30328_0_gram127_right_eq box30328_0_gram128_checked box30328_0_gram129_checked

def box30328_0_gram125 : Tree 12 := .split 2 0x72a5ba75 0 5 (180177260714721) box30328_0_gram126 box30328_0_gram127
private theorem box30328_0_gram125_checked : box30328_0_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram117_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram125_run box30328_0_gram125_left_eq box30328_0_gram125_right_eq box30328_0_gram126_checked box30328_0_gram127_checked

def box30328_0_gram117 : Tree 12 := .split 0 0x0 5 7 (-157600471973857) box30328_0_gram118 box30328_0_gram125
theorem box30328_0_gram117_checked : box30328_0_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram116_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram117_run box30328_0_gram117_left_eq box30328_0_gram117_right_eq box30328_0_gram118_checked box30328_0_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
