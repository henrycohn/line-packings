module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_4_gram74_run : box30328_4_gram73_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram73_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram73_left

private def box30328_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_left 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram74_left : Option (Grid 12) := box30328_4_gram74_leftRows.map Grid.ofRows
private theorem box30328_4_gram74_left_eq : splitChild? row30328Orientation.signs box30328_4_gram73_left 0 0 5 7 (-159029961506795) false = box30328_4_gram74_left := by decide +kernel

private def box30328_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram73_left 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram74_right : Option (Grid 12) := box30328_4_gram74_rightRows.map Grid.ofRows
private theorem box30328_4_gram74_right_eq : splitChild? row30328Orientation.signs box30328_4_gram73_left 0 0 5 7 (-159029961506795) true = box30328_4_gram74_right := by decide +kernel

private def box30328_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram74_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram75_run0 : Option (Grid 12) := box30328_4_gram75_run0Rows.map Grid.ofRows
private theorem box30328_4_gram75_run0_eq : (box30328_4_gram74_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_4_gram75_run0 := by decide +kernel

private def box30328_4_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram75_run0.bind (run row30328Orientation.signs 31 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5))).map Grid.toRows)
private def box30328_4_gram75_run32 : Option (Grid 12) := box30328_4_gram75_run32Rows.map Grid.ofRows
private theorem box30328_4_gram75_run32_eq : (box30328_4_gram75_run0.bind (run row30328Orientation.signs 31 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5)) = box30328_4_gram75_run32 := by decide +kernel

private theorem box30328_4_gram75_run : box30328_4_gram74_left.bind (run row30328Orientation.signs 63 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_4_gram75_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75 box30328_4_gram75_run0_eq (box30328_4_gram75_run32_eq)

def box30328_4_gram75 : Tree 12 := .close 63 0x9762927176b071b097a072a091702170912021ba90a79276907697a2b1a2b0a290a270a2b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051a120712072b5b2a5a07272a0ba70b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_4_gram75_checked : box30328_4_gram75.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram75_run (by decide +kernel)

private def box30328_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram74_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_4_gram76_run0 : Option (Grid 12) := box30328_4_gram76_run0Rows.map Grid.ofRows
private theorem box30328_4_gram76_run0_eq : (box30328_4_gram74_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_4_gram76_run0 := by decide +kernel

private theorem box30328_4_gram76_run : box30328_4_gram74_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_4_gram76_run0 :=
  box30328_4_gram76_run0_eq

private def box30328_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram76_run0 0 0 0 5 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram76_left : Option (Grid 12) := box30328_4_gram76_leftRows.map Grid.ofRows
private theorem box30328_4_gram76_left_eq : splitChild? row30328Orientation.signs box30328_4_gram76_run0 0 0 0 5 (133852244287610) false = box30328_4_gram76_left := by decide +kernel

private def box30328_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram76_run0 0 0 0 5 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram76_right : Option (Grid 12) := box30328_4_gram76_rightRows.map Grid.ofRows
private theorem box30328_4_gram76_right_eq : splitChild? row30328Orientation.signs box30328_4_gram76_run0 0 0 0 5 (133852244287610) true = box30328_4_gram76_right := by decide +kernel

private def box30328_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram76_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_4_gram77_run0 : Option (Grid 12) := box30328_4_gram77_run0Rows.map Grid.ofRows
private theorem box30328_4_gram77_run0_eq : (box30328_4_gram76_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150)) = box30328_4_gram77_run0 := by decide +kernel

private theorem box30328_4_gram77_run : box30328_4_gram76_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150) = box30328_4_gram77_run0 :=
  box30328_4_gram77_run0_eq

def box30328_4_gram77 : Tree 12 := .close 10 0xa210a0b770b5b075b052b210b0a7b052a0512150
private theorem box30328_4_gram77_checked : box30328_4_gram77.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram76_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram77_run (by decide +kernel)

private def box30328_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram76_right.bind (run row30328Orientation.signs 23 0x70a5a072a05172a0a120a0b772b5b052a051b210a1b7b0a7a072a05172a0712072b571a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_4_gram78_run0 : Option (Grid 12) := box30328_4_gram78_run0Rows.map Grid.ofRows
private theorem box30328_4_gram78_run0_eq : (box30328_4_gram76_right.bind (run row30328Orientation.signs 23 0x70a5a072a05172a0a120a0b772b5b052a051b210a1b7b0a7a072a05172a0712072b571a5a152b052b251a0512150)) = box30328_4_gram78_run0 := by decide +kernel

private theorem box30328_4_gram78_run : box30328_4_gram76_right.bind (run row30328Orientation.signs 23 0x70a5a072a05172a0a120a0b772b5b052a051b210a1b7b0a7a072a05172a0712072b571a5a152b052b251a0512150) = box30328_4_gram78_run0 :=
  box30328_4_gram78_run0_eq

def box30328_4_gram78 : Tree 12 := .close 23 0x70a5a072a05172a0a120a0b772b5b052a051b210a1b7b0a7a072a05172a0712072b571a5a152b052b251a0512150
private theorem box30328_4_gram78_checked : box30328_4_gram78.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram76_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram78_run (by decide +kernel)

def box30328_4_gram76 : Tree 12 := .split 2 0xa1b5ba75 0 5 (133852244287610) box30328_4_gram77 box30328_4_gram78
private theorem box30328_4_gram76_checked : box30328_4_gram76.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram76_run box30328_4_gram76_left_eq box30328_4_gram76_right_eq box30328_4_gram77_checked box30328_4_gram78_checked

def box30328_4_gram74 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram75 box30328_4_gram76
theorem box30328_4_gram74_checked : box30328_4_gram74.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram74_run box30328_4_gram74_left_eq box30328_4_gram74_right_eq box30328_4_gram75_checked box30328_4_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
