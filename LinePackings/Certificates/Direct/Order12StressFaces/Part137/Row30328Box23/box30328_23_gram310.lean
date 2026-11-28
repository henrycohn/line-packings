module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram309_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_23_gram310_run0 : Option (Grid 12) := box30328_23_gram310_run0Rows.map Grid.ofRows
private theorem box30328_23_gram310_run0_eq : (box30328_23_gram309_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_23_gram310_run0 := by decide +kernel

private theorem box30328_23_gram310_run : box30328_23_gram309_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_23_gram310_run0 :=
  box30328_23_gram310_run0_eq

private def box30328_23_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram310_run0 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram310_left : Option (Grid 12) := box30328_23_gram310_leftRows.map Grid.ofRows
private theorem box30328_23_gram310_left_eq : splitChild? row30328Orientation.signs box30328_23_gram310_run0 0 0 5 7 (-187456383755066) false = box30328_23_gram310_left := by decide +kernel

private def box30328_23_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram310_run0 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram310_right : Option (Grid 12) := box30328_23_gram310_rightRows.map Grid.ofRows
private theorem box30328_23_gram310_right_eq : splitChild? row30328Orientation.signs box30328_23_gram310_run0 0 0 5 7 (-187456383755066) true = box30328_23_gram310_right := by decide +kernel

private def box30328_23_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram310_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052b271b071a051ba21a1b071b072a0a670a270b170217072b571a5a0726072b052b271b071a051a1b071b072a0a072b052a05172b5a1b571b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram311_run0 : Option (Grid 12) := box30328_23_gram311_run0Rows.map Grid.ofRows
private theorem box30328_23_gram311_run0_eq : (box30328_23_gram310_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052b271b071a051ba21a1b071b072a0a670a270b170217072b571a5a0726072b052b271b071a051a1b071b072a0a072b052a05172b5a1b571b5b2a571a5b0a5ba75)) = box30328_23_gram311_run0 := by decide +kernel

private def box30328_23_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram311_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052))).map Grid.toRows)
private def box30328_23_gram311_run32 : Option (Grid 12) := box30328_23_gram311_run32Rows.map Grid.ofRows
private theorem box30328_23_gram311_run32_eq : (box30328_23_gram311_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052)) = box30328_23_gram311_run32 := by decide +kernel

private def box30328_23_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram311_run32.bind (run row30328Orientation.signs 13 0x641064a961a940a990a790a6907670a2a67291726172a0726072))).map Grid.toRows)
private def box30328_23_gram311_run64 : Option (Grid 12) := box30328_23_gram311_run64Rows.map Grid.ofRows
private theorem box30328_23_gram311_run64_eq : (box30328_23_gram311_run32.bind (run row30328Orientation.signs 13 0x641064a961a940a990a790a6907670a2a67291726172a0726072)) = box30328_23_gram311_run64 := by decide +kernel

private theorem box30328_23_gram311_run : box30328_23_gram310_left.bind (run row30328Orientation.signs 77 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052b271b071a051ba21a1b071b072a0a670a270b170217072b571a5a0726072b052b271b071a051a1b071b072a0a072b052a05172b5a1b571b5b2a571a5b0a5ba75) = box30328_23_gram311_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052b271b071a051ba21a1b071b072a0a670a270b170217072b571a5a0726072b052b271b071a051a1b071b072a0a072b052a05172b5a1b571b5b2a571a5b0a5ba75 box30328_23_gram311_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052 box30328_23_gram311_run32_eq (box30328_23_gram311_run64_eq))

def box30328_23_gram311 : Tree 12 := .close 77 0x641064a961a940a990a790a6907670a2a67291726172a0726072a0b1a4514051a6b076b0a1b097a072a0ba70a270b17021ba90a2a0726072b05254a1b071a451a051ba2176b0a1b071b0b2a072a0ba70a270b17092a6a072b052b271b071a051ba21a1b071b072a0a670a270b170217072b571a5a0726072b052b271b071a051a1b071b072a0a072b052a05172b5a1b571b5b2a571a5b0a5ba75
private theorem box30328_23_gram311_checked : box30328_23_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram310_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram311_run (by decide +kernel)

private def box30328_23_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram310_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617272b1b271a6b076b071b097a072a0ba70b170217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_23_gram312_run0 : Option (Grid 12) := box30328_23_gram312_run0Rows.map Grid.ofRows
private theorem box30328_23_gram312_run0_eq : (box30328_23_gram310_right.bind (run row30328Orientation.signs 32 0x61a9a1729172617272b1b271a6b076b071b097a072a0ba70b170217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_23_gram312_run0 := by decide +kernel

private def box30328_23_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram312_run0.bind (run row30328Orientation.signs 11 0x61a9a1729172617272b1b271a6b076b071b097a072a0))).map Grid.toRows)
private def box30328_23_gram312_run32 : Option (Grid 12) := box30328_23_gram312_run32Rows.map Grid.ofRows
private theorem box30328_23_gram312_run32_eq : (box30328_23_gram312_run0.bind (run row30328Orientation.signs 11 0x61a9a1729172617272b1b271a6b076b071b097a072a0)) = box30328_23_gram312_run32 := by decide +kernel

private theorem box30328_23_gram312_run : box30328_23_gram310_right.bind (run row30328Orientation.signs 43 0x61a9a1729172617272b1b271a6b076b071b097a072a0ba70b170217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_23_gram312_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a9a1729172617272b1b271a6b076b071b097a072a0ba70b170217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_23_gram312_run0_eq (box30328_23_gram312_run32_eq)

def box30328_23_gram312 : Tree 12 := .close 43 0x61a9a1729172617272b1b271a6b076b071b097a072a0ba70b170217072b571a590a2a0726072b052b271b071a051a1b071b072a092a672b571a5a672a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_23_gram312_checked : box30328_23_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram312_run (by decide +kernel)

def box30328_23_gram310 : Tree 12 := .split 1 0x72a0 5 7 (-187456383755066) box30328_23_gram311 box30328_23_gram312
theorem box30328_23_gram310_checked : box30328_23_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram310_run box30328_23_gram310_left_eq box30328_23_gram310_right_eq box30328_23_gram311_checked box30328_23_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
