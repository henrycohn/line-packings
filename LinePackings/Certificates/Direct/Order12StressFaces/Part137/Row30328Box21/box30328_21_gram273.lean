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
private def box30328_21_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram272_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
private def box30328_21_gram273_run0 : Option (Grid 12) := box30328_21_gram273_run0Rows.map Grid.ofRows
private theorem box30328_21_gram273_run0_eq : (box30328_21_gram272_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_21_gram273_run0 := by decide +kernel

private theorem box30328_21_gram273_run : box30328_21_gram272_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_21_gram273_run0 :=
  box30328_21_gram273_run0_eq

private def box30328_21_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram273_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram273_left : Option (Grid 12) := box30328_21_gram273_leftRows.map Grid.ofRows
private theorem box30328_21_gram273_left_eq : splitChild? row30328Orientation.signs box30328_21_gram273_run0 0 0 0 7 (47813236682661) false = box30328_21_gram273_left := by decide +kernel

private def box30328_21_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram273_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram273_right : Option (Grid 12) := box30328_21_gram273_rightRows.map Grid.ofRows
private theorem box30328_21_gram273_right_eq : splitChild? row30328Orientation.signs box30328_21_gram273_run0 0 0 0 7 (47813236682661) true = box30328_21_gram273_right := by decide +kernel

private def box30328_21_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram273_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0))).map Grid.toRows)
private def box30328_21_gram274_run0 : Option (Grid 12) := box30328_21_gram274_run0Rows.map Grid.ofRows
private theorem box30328_21_gram274_run0_eq : (box30328_21_gram273_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0)) = box30328_21_gram274_run0 := by decide +kernel

private theorem box30328_21_gram274_run : box30328_21_gram273_left.bind (run row30328Orientation.signs 3 0x72a0a07272a0) = box30328_21_gram274_run0 :=
  box30328_21_gram274_run0_eq

private def box30328_21_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram274_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram274_left : Option (Grid 12) := box30328_21_gram274_leftRows.map Grid.ofRows
private theorem box30328_21_gram274_left_eq : splitChild? row30328Orientation.signs box30328_21_gram274_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram274_left := by decide +kernel

private def box30328_21_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram274_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram274_right : Option (Grid 12) := box30328_21_gram274_rightRows.map Grid.ofRows
private theorem box30328_21_gram274_right_eq : splitChild? row30328Orientation.signs box30328_21_gram274_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram274_right := by decide +kernel

private def box30328_21_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram274_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b05254a1b071a451a051a6b0a1b071b0b2a072a0ba70a27092a672b571a5a0726072b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram275_run0 : Option (Grid 12) := box30328_21_gram275_run0Rows.map Grid.ofRows
private theorem box30328_21_gram275_run0_eq : (box30328_21_gram274_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b05254a1b071a451a051a6b0a1b071b0b2a072a0ba70a27092a672b571a5a0726072b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75)) = box30328_21_gram275_run0 := by decide +kernel

private def box30328_21_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram275_run0.bind (run row30328Orientation.signs 31 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052))).map Grid.toRows)
private def box30328_21_gram275_run32 : Option (Grid 12) := box30328_21_gram275_run32Rows.map Grid.ofRows
private theorem box30328_21_gram275_run32_eq : (box30328_21_gram275_run0.bind (run row30328Orientation.signs 31 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052)) = box30328_21_gram275_run32 := by decide +kernel

private theorem box30328_21_gram275_run : box30328_21_gram274_left.bind (run row30328Orientation.signs 63 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b05254a1b071a451a051a6b0a1b071b0b2a072a0ba70a27092a672b571a5a0726072b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75) = box30328_21_gram275_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b05254a1b071a451a051a6b0a1b071b0b2a072a0ba70a27092a672b571a5a0726072b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75 box30328_21_gram275_run0_eq (box30328_21_gram275_run32_eq)

def box30328_21_gram275 : Tree 12 := .close 63 0x641064a961a940a990a790a6907697a290a2a672917261726072a0b1a4514051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b05254a1b071a451a051a6b0a1b071b0b2a072a0ba70a27092a672b571a5a0726072b052b271b071a051a1b071b072a071a5a072b052a05172b5a1b5b2a5b0a5ba75
private theorem box30328_21_gram275_checked : box30328_21_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram275_run (by decide +kernel)

private def box30328_21_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram274_right.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b2a0ba70b170217072b570a2a072b052a2b172b1b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram276_run0 : Option (Grid 12) := box30328_21_gram276_run0Rows.map Grid.ofRows
private theorem box30328_21_gram276_run0_eq : (box30328_21_gram274_right.bind (run row30328Orientation.signs 32 0x72b172a1a1b071b0b2a0ba70b170217072b570a2a072b052a2b172b1b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_21_gram276_run0 := by decide +kernel

private def box30328_21_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram276_run0.bind (run row30328Orientation.signs 6 0x72b172a1a1b071b0b2a0ba70))).map Grid.toRows)
private def box30328_21_gram276_run32 : Option (Grid 12) := box30328_21_gram276_run32Rows.map Grid.ofRows
private theorem box30328_21_gram276_run32_eq : (box30328_21_gram276_run0.bind (run row30328Orientation.signs 6 0x72b172a1a1b071b0b2a0ba70)) = box30328_21_gram276_run32 := by decide +kernel

private theorem box30328_21_gram276_run : box30328_21_gram274_right.bind (run row30328Orientation.signs 38 0x72b172a1a1b071b0b2a0ba70b170217072b570a2a072b052a2b172b1b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_21_gram276_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x72b172a1a1b071b0b2a0ba70b170217072b570a2a072b052a2b172b1b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_21_gram276_run0_eq (box30328_21_gram276_run32_eq)

def box30328_21_gram276 : Tree 12 := .close 38 0x72b172a1a1b071b0b2a0ba70b170217072b570a2a072b052a2b172b1b271b071a051ba21a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_21_gram276_checked : box30328_21_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram274_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram276_run (by decide +kernel)

def box30328_21_gram274 : Tree 12 := .split 3 0x72a0a07272a0 5 7 (-186837611313986) box30328_21_gram275 box30328_21_gram276
private theorem box30328_21_gram274_checked : box30328_21_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram274_run box30328_21_gram274_left_eq box30328_21_gram274_right_eq box30328_21_gram275_checked box30328_21_gram276_checked

private theorem box30328_21_gram277_run : box30328_21_gram273_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram273_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram273_right

private def box30328_21_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram273_right 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram277_left : Option (Grid 12) := box30328_21_gram277_leftRows.map Grid.ofRows
private theorem box30328_21_gram277_left_eq : splitChild? row30328Orientation.signs box30328_21_gram273_right 0 0 5 7 (-186837611313986) false = box30328_21_gram277_left := by decide +kernel

private def box30328_21_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram273_right 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram277_right : Option (Grid 12) := box30328_21_gram277_rightRows.map Grid.ofRows
private theorem box30328_21_gram277_right_eq : splitChild? row30328Orientation.signs box30328_21_gram273_right 0 0 5 7 (-186837611313986) true = box30328_21_gram277_right := by decide +kernel

private def box30328_21_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram277_left.bind (run row30328Orientation.signs 15 0x72b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram278_run0 : Option (Grid 12) := box30328_21_gram278_run0Rows.map Grid.ofRows
private theorem box30328_21_gram278_run0_eq : (box30328_21_gram277_left.bind (run row30328Orientation.signs 15 0x72b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75)) = box30328_21_gram278_run0 := by decide +kernel

private theorem box30328_21_gram278_run : box30328_21_gram277_left.bind (run row30328Orientation.signs 15 0x72b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75) = box30328_21_gram278_run0 :=
  box30328_21_gram278_run0_eq

private def box30328_21_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram278_run0 0 0 0 5 (173557726379321) false).map Grid.toRows)
private def box30328_21_gram278_left : Option (Grid 12) := box30328_21_gram278_leftRows.map Grid.ofRows
private theorem box30328_21_gram278_left_eq : splitChild? row30328Orientation.signs box30328_21_gram278_run0 0 0 0 5 (173557726379321) false = box30328_21_gram278_left := by decide +kernel

private def box30328_21_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram278_run0 0 0 0 5 (173557726379321) true).map Grid.toRows)
private def box30328_21_gram278_right : Option (Grid 12) := box30328_21_gram278_rightRows.map Grid.ofRows
private theorem box30328_21_gram278_right_eq : splitChild? row30328Orientation.signs box30328_21_gram278_run0 0 0 0 5 (173557726379321) true = box30328_21_gram278_right := by decide +kernel

private def box30328_21_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram278_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5b0a5b052a051a6b0a1b0b2a0a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a072a0a0b5b0a565b2b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a02150))).map Grid.toRows)
private def box30328_21_gram279_run0 : Option (Grid 12) := box30328_21_gram279_run0Rows.map Grid.ofRows
private theorem box30328_21_gram279_run0_eq : (box30328_21_gram278_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5b0a5b052a051a6b0a1b0b2a0a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a072a0a0b5b0a565b2b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a02150)) = box30328_21_gram279_run0 := by decide +kernel

private def box30328_21_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram279_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_21_gram279_run32 : Option (Grid 12) := box30328_21_gram279_run32Rows.map Grid.ofRows
private theorem box30328_21_gram279_run32_eq : (box30328_21_gram279_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5)) = box30328_21_gram279_run32 := by decide +kernel

private def box30328_21_gram279_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram279_run32.bind (run row30328Orientation.signs 23 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a5))).map Grid.toRows)
private def box30328_21_gram279_run64 : Option (Grid 12) := box30328_21_gram279_run64Rows.map Grid.ofRows
private theorem box30328_21_gram279_run64_eq : (box30328_21_gram279_run32.bind (run row30328Orientation.signs 23 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a5)) = box30328_21_gram279_run64 := by decide +kernel

private theorem box30328_21_gram279_run : box30328_21_gram278_left.bind (run row30328Orientation.signs 87 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5b0a5b052a051a6b0a1b0b2a0a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a072a0a0b5b0a565b2b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a02150) = box30328_21_gram279_run64 :=
  run_from_eq row30328Orientation.signs 32 55 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5b0a5b052a051a6b0a1b0b2a0a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a072a0a0b5b0a565b2b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a02150 box30328_21_gram279_run0_eq (run_from_eq row30328Orientation.signs 32 23 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5 box30328_21_gram279_run32_eq (box30328_21_gram279_run64_eq))

private def box30328_21_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram279_run64 0 0 0 7 (59244553927812) false).map Grid.toRows)
private def box30328_21_gram279_left : Option (Grid 12) := box30328_21_gram279_leftRows.map Grid.ofRows
private theorem box30328_21_gram279_left_eq : splitChild? row30328Orientation.signs box30328_21_gram279_run64 0 0 0 7 (59244553927812) false = box30328_21_gram279_left := by decide +kernel

private def box30328_21_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram279_run64 0 0 0 7 (59244553927812) true).map Grid.toRows)
private def box30328_21_gram279_right : Option (Grid 12) := box30328_21_gram279_rightRows.map Grid.ofRows
private theorem box30328_21_gram279_right_eq : splitChild? row30328Orientation.signs box30328_21_gram279_run64 0 0 0 7 (59244553927812) true = box30328_21_gram279_right := by decide +kernel

private def box30328_21_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram279_left.bind (run row30328Orientation.signs 32 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0ba70b37021ba61a990a792769076a0b597a2b3a2b1a290a2a172917261726072b05254b1a2b1b271b071a05176b0a1b071b097a072a032a0ba70a370a270b170))).map Grid.toRows)
private def box30328_21_gram280_run0 : Option (Grid 12) := box30328_21_gram280_run0Rows.map Grid.ofRows
private theorem box30328_21_gram280_run0_eq : (box30328_21_gram279_left.bind (run row30328Orientation.signs 32 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0ba70b37021ba61a990a792769076a0b597a2b3a2b1a290a2a172917261726072b05254b1a2b1b271b071a05176b0a1b071b097a072a032a0ba70a370a270b170)) = box30328_21_gram280_run0 := by decide +kernel

private def box30328_21_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram280_run0.bind (run row30328Orientation.signs 32 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0))).map Grid.toRows)
private def box30328_21_gram280_run32 : Option (Grid 12) := box30328_21_gram280_run32Rows.map Grid.ofRows
private theorem box30328_21_gram280_run32_eq : (box30328_21_gram280_run0.bind (run row30328Orientation.signs 32 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0)) = box30328_21_gram280_run32 := by decide +kernel

private def box30328_21_gram280_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram280_run32.bind (run row30328Orientation.signs 4 0x64b0b470b4607460))).map Grid.toRows)
private def box30328_21_gram280_run64 : Option (Grid 12) := box30328_21_gram280_run64Rows.map Grid.ofRows
private theorem box30328_21_gram280_run64_eq : (box30328_21_gram280_run32.bind (run row30328Orientation.signs 4 0x64b0b470b4607460)) = box30328_21_gram280_run64 := by decide +kernel

private theorem box30328_21_gram280_run : box30328_21_gram279_left.bind (run row30328Orientation.signs 68 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0ba70b37021ba61a990a792769076a0b597a2b3a2b1a290a2a172917261726072b05254b1a2b1b271b071a05176b0a1b071b097a072a032a0ba70a370a270b170) = box30328_21_gram280_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0ba70b37021ba61a990a792769076a0b597a2b3a2b1a290a2a172917261726072b05254b1a2b1b271b071a05176b0a1b071b097a072a032a0ba70a370a270b170 box30328_21_gram280_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0 box30328_21_gram280_run32_eq (box30328_21_gram280_run64_eq))

def box30328_21_gram280 : Tree 12 := .close 68 0x64b0b470b4607460645074306510b4105410431064a961a940a943b831b791769076a0b5b0a565b297a2b0a290a26072a2b19271a451a0514051a6b076b0a1b071b097a0b2a072a0ba70b37021ba61a990a792769076a0b597a2b3a2b1a290a2a172917261726072b05254b1a2b1b271b071a05176b0a1b071b097a072a032a0ba70a370a270b170
private theorem box30328_21_gram280_checked : box30328_21_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram280_run (by decide +kernel)

private def box30328_21_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram279_right.bind (run row30328Orientation.signs 32 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b782b68653825391724051a6b065b082a0b37032703170421063b831b782b6b0a586738073a85387536072b05274b1b27171b097a0b3a072a0b370a37063705370))).map Grid.toRows)
private def box30328_21_gram281_run0 : Option (Grid 12) := box30328_21_gram281_run0Rows.map Grid.ofRows
private theorem box30328_21_gram281_run0_eq : (box30328_21_gram279_right.bind (run row30328Orientation.signs 32 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b782b68653825391724051a6b065b082a0b37032703170421063b831b782b6b0a586738073a85387536072b05274b1b27171b097a0b3a072a0b370a37063705370)) = box30328_21_gram281_run0 := by decide +kernel

private def box30328_21_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram281_run0.bind (run row30328Orientation.signs 28 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b7))).map Grid.toRows)
private def box30328_21_gram281_run32 : Option (Grid 12) := box30328_21_gram281_run32Rows.map Grid.ofRows
private theorem box30328_21_gram281_run32_eq : (box30328_21_gram281_run0.bind (run row30328Orientation.signs 28 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b7)) = box30328_21_gram281_run32 := by decide +kernel

private theorem box30328_21_gram281_run : box30328_21_gram279_right.bind (run row30328Orientation.signs 60 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b782b68653825391724051a6b065b082a0b37032703170421063b831b782b6b0a586738073a85387536072b05274b1b27171b097a0b3a072a0b370a37063705370) = box30328_21_gram281_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b782b68653825391724051a6b065b082a0b37032703170421063b831b782b6b0a586738073a85387536072b05274b1b27171b097a0b3a072a0b370a37063705370 box30328_21_gram281_run0_eq (box30328_21_gram281_run32_eq)

def box30328_21_gram281 : Tree 12 := .close 60 0x436242b1b47142717461436163416431748064a961a963b8918474838653a480a8708730813063b843b88073a853875361728052531053b782b68653825391724051a6b065b082a0b37032703170421063b831b782b6b0a586738073a85387536072b05274b1b27171b097a0b3a072a0b370a37063705370
private theorem box30328_21_gram281_checked : box30328_21_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram281_run (by decide +kernel)

def box30328_21_gram279 : Tree 12 := .split 87 0xa2b5b1a5b271a051ba21a1b071b0a0b5b1a5b0a5b052b271a051ba21a1b071b072a0a8b792a6a2b5a0b5b1a5b0a590a2a6726372b052a051ba2187b0a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0327092a6a2b5a0b5b1a5b0a5b052a051a6b0a1b0b2a0a2b5a0b5b1a5b0a56072b052a051ba21a1b0b2a072a0a0b5b0a565b2b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a02150 0 7 (59244553927812) box30328_21_gram280 box30328_21_gram281
private theorem box30328_21_gram279_checked : box30328_21_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram279_run box30328_21_gram279_left_eq box30328_21_gram279_right_eq box30328_21_gram280_checked box30328_21_gram281_checked

private def box30328_21_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram278_right.bind (run row30328Orientation.signs 32 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5a0b5b1a56072b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a8b7a0b5b0a580738753b1a2b052a2b1b271a051ba21a1b05370725071502150))).map Grid.toRows)
private def box30328_21_gram282_run0 : Option (Grid 12) := box30328_21_gram282_run0Rows.map Grid.ofRows
private theorem box30328_21_gram282_run0_eq : (box30328_21_gram278_right.bind (run row30328Orientation.signs 32 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5a0b5b1a56072b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a8b7a0b5b0a580738753b1a2b052a2b1b271a051ba21a1b05370725071502150)) = box30328_21_gram282_run0 := by decide +kernel

private def box30328_21_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram282_run0.bind (run row30328Orientation.signs 14 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5))).map Grid.toRows)
private def box30328_21_gram282_run32 : Option (Grid 12) := box30328_21_gram282_run32Rows.map Grid.ofRows
private theorem box30328_21_gram282_run32_eq : (box30328_21_gram282_run0.bind (run row30328Orientation.signs 14 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5)) = box30328_21_gram282_run32 := by decide +kernel

private theorem box30328_21_gram282_run : box30328_21_gram278_right.bind (run row30328Orientation.signs 46 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5a0b5b1a56072b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a8b7a0b5b0a580738753b1a2b052a2b1b271a051ba21a1b05370725071502150) = box30328_21_gram282_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5a0b5b1a56072b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a8b7a0b5b0a580738753b1a2b052a2b1b271a051ba21a1b05370725071502150 box30328_21_gram282_run0_eq (box30328_21_gram282_run32_eq)

private def box30328_21_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram282_run32 0 0 0 7 (59244553927812) false).map Grid.toRows)
private def box30328_21_gram282_left : Option (Grid 12) := box30328_21_gram282_leftRows.map Grid.ofRows
private theorem box30328_21_gram282_left_eq : splitChild? row30328Orientation.signs box30328_21_gram282_run32 0 0 0 7 (59244553927812) false = box30328_21_gram282_left := by decide +kernel

private def box30328_21_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram282_run32 0 0 0 7 (59244553927812) true).map Grid.toRows)
private def box30328_21_gram282_right : Option (Grid 12) := box30328_21_gram282_rightRows.map Grid.ofRows
private theorem box30328_21_gram282_right_eq : splitChild? row30328Orientation.signs box30328_21_gram282_run32 0 0 0 7 (59244553927812) true = box30328_21_gram282_right := by decide +kernel

private def box30328_21_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram282_left.bind (run row30328Orientation.signs 32 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b882b64296a2b5a0b5b1a5b0a5a85387538653825365b2b3a290a26372a172a0726072b052b271a051405176b0a1b071b082a072a032a0ba70b370a37063705370))).map Grid.toRows)
private def box30328_21_gram283_run0 : Option (Grid 12) := box30328_21_gram283_run0Rows.map Grid.ofRows
private theorem box30328_21_gram283_run0_eq : (box30328_21_gram282_left.bind (run row30328Orientation.signs 32 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b882b64296a2b5a0b5b1a5b0a5a85387538653825365b2b3a290a26372a172a0726072b052b271a051405176b0a1b071b082a072a032a0ba70b370a37063705370)) = box30328_21_gram283_run0 := by decide +kernel

private def box30328_21_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram283_run0.bind (run row30328Orientation.signs 32 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b8))).map Grid.toRows)
private def box30328_21_gram283_run32 : Option (Grid 12) := box30328_21_gram283_run32Rows.map Grid.ofRows
private theorem box30328_21_gram283_run32_eq : (box30328_21_gram283_run0.bind (run row30328Orientation.signs 32 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b8)) = box30328_21_gram283_run32 := by decide +kernel

private def box30328_21_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram283_run32.bind (run row30328Orientation.signs 24 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653))).map Grid.toRows)
private def box30328_21_gram283_run64 : Option (Grid 12) := box30328_21_gram283_run64Rows.map Grid.ofRows
private theorem box30328_21_gram283_run64_eq : (box30328_21_gram283_run32.bind (run row30328Orientation.signs 24 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653)) = box30328_21_gram283_run64 := by decide +kernel

private theorem box30328_21_gram283_run : box30328_21_gram282_left.bind (run row30328Orientation.signs 88 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b882b64296a2b5a0b5b1a5b0a5a85387538653825365b2b3a290a26372a172a0726072b052b271a051405176b0a1b071b082a072a032a0ba70b370a37063705370) = box30328_21_gram283_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b882b64296a2b5a0b5b1a5b0a5a85387538653825365b2b3a290a26372a172a0726072b052b271a051405176b0a1b071b082a072a032a0ba70b370a37063705370 box30328_21_gram283_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b8 box30328_21_gram283_run32_eq (box30328_21_gram283_run64_eq))

def box30328_21_gram283 : Tree 12 := .close 88 0x6194918498729172617287328132643176b071b097a072a03270317064a961a963b882b692769076a2b5a0b5b0a58653825365b2b3a281a271a290a2a482917261726072b052a83272b1a0514231ba21a6b076b0a1b071b097a0b2a072a0ba70b370a3706370327031703120421063b882b64296a2b5a0b5b1a5b0a5a85387538653825365b2b3a290a26372a172a0726072b052b271a051405176b0a1b071b082a072a032a0ba70b370a37063705370
private theorem box30328_21_gram283_checked : box30328_21_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram282_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram283_run (by decide +kernel)

private def box30328_21_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram282_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram284_run0 : Option (Grid 12) := box30328_21_gram284_run0Rows.map Grid.ofRows
private theorem box30328_21_gram284_run0_eq : (box30328_21_gram282_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram284_run0 := by decide +kernel

private theorem box30328_21_gram284_run : box30328_21_gram282_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram284_run0 :=
  box30328_21_gram284_run0_eq

def box30328_21_gram284 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram284_checked : box30328_21_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram284_run (by decide +kernel)

def box30328_21_gram282 : Tree 12 := .split 46 0x82b692a6a2b5a0b5b1a5b0a5a853b052a051ba21a6b0a1b0b2a0a2b5a0b5b1a56072b052a051a1b0b2a0a2b5a0b5b1a5b0a5b052a051ba21a1b0b2a0a8b7a0b5b0a580738753b1a2b052a2b1b271a051ba21a1b05370725071502150 0 7 (59244553927812) box30328_21_gram283 box30328_21_gram284
private theorem box30328_21_gram282_checked : box30328_21_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram282_run box30328_21_gram282_left_eq box30328_21_gram282_right_eq box30328_21_gram283_checked box30328_21_gram284_checked

def box30328_21_gram278 : Tree 12 := .split 15 0x72b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052a051a1b5b2a5b0a5ba75 0 5 (173557726379321) box30328_21_gram279 box30328_21_gram282
private theorem box30328_21_gram278_checked : box30328_21_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram277_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram278_run box30328_21_gram278_left_eq box30328_21_gram278_right_eq box30328_21_gram279_checked box30328_21_gram282_checked

private def box30328_21_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram277_right.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5a072b052b071a051a1b0b2a072a072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram285_run0 : Option (Grid 12) := box30328_21_gram285_run0Rows.map Grid.ofRows
private theorem box30328_21_gram285_run0_eq : (box30328_21_gram277_right.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5a072b052b071a051a1b0b2a072a072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a051712072b5a1b5b2a5ba75)) = box30328_21_gram285_run0 := by decide +kernel

private def box30328_21_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram285_run0.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071))).map Grid.toRows)
private def box30328_21_gram285_run32 : Option (Grid 12) := box30328_21_gram285_run32Rows.map Grid.ofRows
private theorem box30328_21_gram285_run32_eq : (box30328_21_gram285_run0.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071)) = box30328_21_gram285_run32 := by decide +kernel

private def box30328_21_gram285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram285_run32.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0))).map Grid.toRows)
private def box30328_21_gram285_run64 : Option (Grid 12) := box30328_21_gram285_run64Rows.map Grid.ofRows
private theorem box30328_21_gram285_run64_eq : (box30328_21_gram285_run32.bind (run row30328Orientation.signs 32 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0)) = box30328_21_gram285_run64 := by decide +kernel

private def box30328_21_gram285_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram285_run64.bind (run row30328Orientation.signs 10 0x31b792a6b370b1703170b3103172b052b071a051))).map Grid.toRows)
private def box30328_21_gram285_run96 : Option (Grid 12) := box30328_21_gram285_run96Rows.map Grid.ofRows
private theorem box30328_21_gram285_run96_eq : (box30328_21_gram285_run64.bind (run row30328Orientation.signs 10 0x31b792a6b370b1703170b3103172b052b071a051)) = box30328_21_gram285_run96 := by decide +kernel

private theorem box30328_21_gram285_run : box30328_21_gram277_right.bind (run row30328Orientation.signs 106 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5a072b052b071a051a1b0b2a072a072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a051712072b5a1b5b2a5ba75) = box30328_21_gram285_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5a072b052b071a051a1b0b2a072a072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a051712072b5a1b5b2a5ba75 box30328_21_gram285_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071 box30328_21_gram285_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0 box30328_21_gram285_run64_eq (box30328_21_gram285_run96_eq)))

private def box30328_21_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram285_run96 0 0 0 5 (173557726379321) false).map Grid.toRows)
private def box30328_21_gram285_left : Option (Grid 12) := box30328_21_gram285_leftRows.map Grid.ofRows
private theorem box30328_21_gram285_left_eq : splitChild? row30328Orientation.signs box30328_21_gram285_run96 0 0 0 5 (173557726379321) false = box30328_21_gram285_left := by decide +kernel

private def box30328_21_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram285_run96 0 0 0 5 (173557726379321) true).map Grid.toRows)
private def box30328_21_gram285_right : Option (Grid 12) := box30328_21_gram285_rightRows.map Grid.ofRows
private theorem box30328_21_gram285_right_eq : splitChild? row30328Orientation.signs box30328_21_gram285_run96 0 0 0 5 (173557726379321) true = box30328_21_gram285_right := by decide +kernel

private def box30328_21_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram285_left.bind (run row30328Orientation.signs 32 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172a0726072b05254a1b071a451a051a6b076b0a1b071b097a0b3a0b2a072a032a0ba70b370a270b170876590a2a67265726072b052a051405165b0a1b021504210))).map Grid.toRows)
private def box30328_21_gram286_run0 : Option (Grid 12) := box30328_21_gram286_run0Rows.map Grid.ofRows
private theorem box30328_21_gram286_run0_eq : (box30328_21_gram285_left.bind (run row30328Orientation.signs 32 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172a0726072b05254a1b071a451a051a6b076b0a1b071b097a0b3a0b2a072a032a0ba70b370a270b170876590a2a67265726072b052a051405165b0a1b021504210)) = box30328_21_gram286_run0 := by decide +kernel

private def box30328_21_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram286_run0.bind (run row30328Orientation.signs 29 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172))).map Grid.toRows)
private def box30328_21_gram286_run32 : Option (Grid 12) := box30328_21_gram286_run32Rows.map Grid.ofRows
private theorem box30328_21_gram286_run32_eq : (box30328_21_gram286_run0.bind (run row30328Orientation.signs 29 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172)) = box30328_21_gram286_run32 := by decide +kernel

private theorem box30328_21_gram286_run : box30328_21_gram285_left.bind (run row30328Orientation.signs 61 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172a0726072b05254a1b071a451a051a6b076b0a1b071b097a0b3a0b2a072a032a0ba70b370a270b170876590a2a67265726072b052a051405165b0a1b021504210) = box30328_21_gram286_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172a0726072b05254a1b071a451a051a6b076b0a1b071b097a0b3a0b2a072a032a0ba70b370a270b170876590a2a67265726072b052a051405165b0a1b021504210 box30328_21_gram286_run0_eq (box30328_21_gram286_run32_eq)

def box30328_21_gram286 : Tree 12 := .close 61 0x408343a2a372a461726140614051643176b0a1b064a072a032a0ba70a270b170317064a942a961a963b831b780b692a68673a372637291726172a0726072b05254a1b071a451a051a6b076b0a1b071b097a0b3a0b2a072a032a0ba70b370a270b170876590a2a67265726072b052a051405165b0a1b021504210
private theorem box30328_21_gram286_checked : box30328_21_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram286_run (by decide +kernel)

private def box30328_21_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram285_right.bind (run row30328Orientation.signs 32 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072b05286b1b271b071a051ba21a1b071b072a032a0b310a8b731b7a2b5b1a58753a372a1726172b052b271b071a051ba21a1b071b072a032a0a2702150b3105310))).map Grid.toRows)
private def box30328_21_gram287_run0 : Option (Grid 12) := box30328_21_gram287_run0Rows.map Grid.ofRows
private theorem box30328_21_gram287_run0_eq : (box30328_21_gram285_right.bind (run row30328Orientation.signs 32 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072b05286b1b271b071a051ba21a1b071b072a032a0b310a8b731b7a2b5b1a58753a372a1726172b052b271b071a051ba21a1b071b072a032a0a2702150b3105310)) = box30328_21_gram287_run0 := by decide +kernel

private def box30328_21_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram287_run0.bind (run row30328Orientation.signs 32 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072))).map Grid.toRows)
private def box30328_21_gram287_run32 : Option (Grid 12) := box30328_21_gram287_run32Rows.map Grid.ofRows
private theorem box30328_21_gram287_run32_eq : (box30328_21_gram287_run0.bind (run row30328Orientation.signs 32 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072)) = box30328_21_gram287_run32 := by decide +kernel

private def box30328_21_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram287_run32.bind (run row30328Orientation.signs 25 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853))).map Grid.toRows)
private def box30328_21_gram287_run64 : Option (Grid 12) := box30328_21_gram287_run64Rows.map Grid.ofRows
private theorem box30328_21_gram287_run64_eq : (box30328_21_gram287_run32.bind (run row30328Orientation.signs 25 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853)) = box30328_21_gram287_run64 := by decide +kernel

private theorem box30328_21_gram287_run : box30328_21_gram285_right.bind (run row30328Orientation.signs 89 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072b05286b1b271b071a051ba21a1b071b072a032a0b310a8b731b7a2b5b1a58753a372a1726172b052b271b071a051ba21a1b071b072a032a0a2702150b3105310) = box30328_21_gram287_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072b05286b1b271b071a051ba21a1b071b072a032a0b310a8b731b7a2b5b1a58753a372a1726172b052b271b071a051ba21a1b071b072a032a0a2702150b3105310 box30328_21_gram287_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072 box30328_21_gram287_run32_eq (box30328_21_gram287_run64_eq))

def box30328_21_gram287 : Tree 12 := .close 89 0x619491849872817287326431316063b843b882b68653825382a032a0b310531061a963b853b782b680b6a2b586738073a853875397a2a3729172a0726072b052b271a051ba21a1b071b072a032a0b37063703170b310531063b853b731b792a6a2b5b1a597a2a6726572a372a172a0726072b05286b1b271b071a051ba21a1b071b072a032a0b310a8b731b7a2b5b1a58753a372a1726172b052b271b071a051ba21a1b071b072a032a0a2702150b3105310
private theorem box30328_21_gram287_checked : box30328_21_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram285_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram287_run (by decide +kernel)

def box30328_21_gram285 : Tree 12 := .split 106 0x31b792a6b370b1703170b3103172b052b071a051a6b0a1b071b0b2a072a032a0a270b1703170a372a0726072b052b071a051a1b071b0b2a072a032a0a270b170a372a072b052b071a051a1b071b0b2a072a032a0b170a372a072b052b071a051a1b071b0b2a072a0a2703270a051a1b072a0a270b17065b26372a072b052b071a051a1b071b0b2a072a03270a072b052b271b071a051a1b071b072a072b571a5a072b052b071a051a1b0b2a072a072b571a5a072b052b071a051a1b0b2a072a071a5b0a5a072b052a051712072b5a1b5b2a5ba75 0 5 (173557726379321) box30328_21_gram286 box30328_21_gram287
private theorem box30328_21_gram285_checked : box30328_21_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram285_run box30328_21_gram285_left_eq box30328_21_gram285_right_eq box30328_21_gram286_checked box30328_21_gram287_checked

def box30328_21_gram277 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram278 box30328_21_gram285
private theorem box30328_21_gram277_checked : box30328_21_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram277_run box30328_21_gram277_left_eq box30328_21_gram277_right_eq box30328_21_gram278_checked box30328_21_gram285_checked

def box30328_21_gram273 : Tree 12 := .split 3 0x6120a0512150 0 7 (47813236682661) box30328_21_gram274 box30328_21_gram277
theorem box30328_21_gram273_checked : box30328_21_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram272_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram273_run box30328_21_gram273_left_eq box30328_21_gram273_right_eq box30328_21_gram274_checked box30328_21_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
