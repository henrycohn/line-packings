module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_5_gram80_run : box30328_5_gram79_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram79_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram79_left

private def box30328_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_left 0 0 5 7 (-159401667357086) false).map Grid.toRows)
private def box30328_5_gram80_left : Option (Grid 12) := box30328_5_gram80_leftRows.map Grid.ofRows
private theorem box30328_5_gram80_left_eq : splitChild? row30328Orientation.signs box30328_5_gram79_left 0 0 5 7 (-159401667357086) false = box30328_5_gram80_left := by decide +kernel

private def box30328_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram79_left 0 0 5 7 (-159401667357086) true).map Grid.toRows)
private def box30328_5_gram80_right : Option (Grid 12) := box30328_5_gram80_rightRows.map Grid.ofRows
private theorem box30328_5_gram80_right_eq : splitChild? row30328Orientation.signs box30328_5_gram79_left 0 0 5 7 (-159401667357086) true = box30328_5_gram80_right := by decide +kernel

private def box30328_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram80_left.bind (run row30328Orientation.signs 32 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a27092a672b5b0a5a672b052b271a05172a0ba70a6702170a12071a5a0726072a05172a0a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram81_run0 : Option (Grid 12) := box30328_5_gram81_run0Rows.map Grid.ofRows
private theorem box30328_5_gram81_run0_eq : (box30328_5_gram80_left.bind (run row30328Orientation.signs 32 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a27092a672b5b0a5a672b052b271a05172a0ba70a6702170a12071a5a0726072a05172a0a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_5_gram81_run0 := by decide +kernel

private def box30328_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram81_run0.bind (run row30328Orientation.signs 32 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a270))).map Grid.toRows)
private def box30328_5_gram81_run32 : Option (Grid 12) := box30328_5_gram81_run32Rows.map Grid.ofRows
private theorem box30328_5_gram81_run32_eq : (box30328_5_gram81_run0.bind (run row30328Orientation.signs 32 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a270)) = box30328_5_gram81_run32 := by decide +kernel

private theorem box30328_5_gram81_run : box30328_5_gram80_left.bind (run row30328Orientation.signs 64 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a27092a672b5b0a5a672b052b271a05172a0ba70a6702170a12071a5a0726072a05172a0a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_5_gram81_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a27092a672b5b0a5a672b052b271a05172a0ba70a6702170a12071a5a0726072a05172a0a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75 box30328_5_gram81_run0_eq (box30328_5_gram81_run32_eq)

def box30328_5_gram81 : Tree 12 := .close 64 0x7196917671a597a291726172927171b097a072a0a270b1702170712075ba21ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b2a072a0ba70a27092a672b5b0a5a672b052b271a05172a0ba70a6702170a12071a5a0726072a05172a0a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_5_gram81_checked : box30328_5_gram81.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram81_run (by decide +kernel)

private def box30328_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram80_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_5_gram82_run0 : Option (Grid 12) := box30328_5_gram82_run0Rows.map Grid.ofRows
private theorem box30328_5_gram82_run0_eq : (box30328_5_gram80_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75)) = box30328_5_gram82_run0 := by decide +kernel

private theorem box30328_5_gram82_run : box30328_5_gram80_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75) = box30328_5_gram82_run0 :=
  box30328_5_gram82_run0_eq

private def box30328_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram82_run0 0 0 0 5 (134169114948800) false).map Grid.toRows)
private def box30328_5_gram82_left : Option (Grid 12) := box30328_5_gram82_leftRows.map Grid.ofRows
private theorem box30328_5_gram82_left_eq : splitChild? row30328Orientation.signs box30328_5_gram82_run0 0 0 0 5 (134169114948800) false = box30328_5_gram82_left := by decide +kernel

private def box30328_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram82_run0 0 0 0 5 (134169114948800) true).map Grid.toRows)
private def box30328_5_gram82_right : Option (Grid 12) := box30328_5_gram82_rightRows.map Grid.ofRows
private theorem box30328_5_gram82_right_eq : splitChild? row30328Orientation.signs box30328_5_gram82_run0 0 0 0 5 (134169114948800) true = box30328_5_gram82_right := by decide +kernel

private def box30328_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram82_left.bind (run row30328Orientation.signs 11 0xa210a0b7b075a072b05272a0b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_5_gram83_run0 : Option (Grid 12) := box30328_5_gram83_run0Rows.map Grid.ofRows
private theorem box30328_5_gram83_run0_eq : (box30328_5_gram82_left.bind (run row30328Orientation.signs 11 0xa210a0b7b075a072b05272a0b210b0a7b052a0512150)) = box30328_5_gram83_run0 := by decide +kernel

private theorem box30328_5_gram83_run : box30328_5_gram82_left.bind (run row30328Orientation.signs 11 0xa210a0b7b075a072b05272a0b210b0a7b052a0512150) = box30328_5_gram83_run0 :=
  box30328_5_gram83_run0_eq

def box30328_5_gram83 : Tree 12 := .close 11 0xa210a0b7b075a072b05272a0b210b0a7b052a0512150
private theorem box30328_5_gram83_checked : box30328_5_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram83_run (by decide +kernel)

private def box30328_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram82_right.bind (run row30328Orientation.signs 30 0xb0a7b075a07570a2a072b052b271a051a12071207210a0b772b571a5a072b052b210a1b7b0a7a05172a0712072b5a0b571a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_5_gram84_run0 : Option (Grid 12) := box30328_5_gram84_run0Rows.map Grid.ofRows
private theorem box30328_5_gram84_run0_eq : (box30328_5_gram82_right.bind (run row30328Orientation.signs 30 0xb0a7b075a07570a2a072b052b271a051a12071207210a0b772b571a5a072b052b210a1b7b0a7a05172a0712072b5a0b571a5a152b052b251a0512150)) = box30328_5_gram84_run0 := by decide +kernel

private theorem box30328_5_gram84_run : box30328_5_gram82_right.bind (run row30328Orientation.signs 30 0xb0a7b075a07570a2a072b052b271a051a12071207210a0b772b571a5a072b052b210a1b7b0a7a05172a0712072b5a0b571a5a152b052b251a0512150) = box30328_5_gram84_run0 :=
  box30328_5_gram84_run0_eq

def box30328_5_gram84 : Tree 12 := .close 30 0xb0a7b075a07570a2a072b052b271a051a12071207210a0b772b571a5a072b052b210a1b7b0a7a05172a0712072b5a0b571a5a152b052b251a0512150
private theorem box30328_5_gram84_checked : box30328_5_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram82_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram84_run (by decide +kernel)

def box30328_5_gram82 : Tree 12 := .split 6 0xa07272b5a1b5b2a572a5ba75 0 5 (134169114948800) box30328_5_gram83 box30328_5_gram84
private theorem box30328_5_gram82_checked : box30328_5_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram80_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram82_run box30328_5_gram82_left_eq box30328_5_gram82_right_eq box30328_5_gram83_checked box30328_5_gram84_checked

def box30328_5_gram80 : Tree 12 := .split 0 0x0 5 7 (-159401667357086) box30328_5_gram81 box30328_5_gram82
theorem box30328_5_gram80_checked : box30328_5_gram80.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram80_run box30328_5_gram80_left_eq box30328_5_gram80_right_eq box30328_5_gram81_checked box30328_5_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
