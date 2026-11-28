module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_2_gram92_run : box30328_2_gram91_left.bind (run row30328Orientation.signs 0 0x0) = box30328_2_gram91_left :=
  run_from_zero row30328Orientation.signs 0 box30328_2_gram91_left

private def box30328_2_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_left 0 0 5 7 (-158296614247601) false).map Grid.toRows)
private def box30328_2_gram92_left : Option (Grid 12) := box30328_2_gram92_leftRows.map Grid.ofRows
private theorem box30328_2_gram92_left_eq : splitChild? row30328Orientation.signs box30328_2_gram91_left 0 0 5 7 (-158296614247601) false = box30328_2_gram92_left := by decide +kernel

private def box30328_2_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram91_left 0 0 5 7 (-158296614247601) true).map Grid.toRows)
private def box30328_2_gram92_right : Option (Grid 12) := box30328_2_gram92_rightRows.map Grid.ofRows
private theorem box30328_2_gram92_right_eq : splitChild? row30328Orientation.signs box30328_2_gram91_left 0 0 5 7 (-158296614247601) true = box30328_2_gram92_right := by decide +kernel

private def box30328_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram92_left.bind (run row30328Orientation.signs 32 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672b052b271a051a1b072a0ba70a670b0a5a0726072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_2_gram93_run0 : Option (Grid 12) := box30328_2_gram93_run0Rows.map Grid.ofRows
private theorem box30328_2_gram93_run0_eq : (box30328_2_gram92_left.bind (run row30328Orientation.signs 32 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672b052b271a051a1b072a0ba70a670b0a5a0726072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_2_gram93_run0 := by decide +kernel

private def box30328_2_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram93_run0.bind (run row30328Orientation.signs 24 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672))).map Grid.toRows)
private def box30328_2_gram93_run32 : Option (Grid 12) := box30328_2_gram93_run32Rows.map Grid.ofRows
private theorem box30328_2_gram93_run32_eq : (box30328_2_gram93_run0.bind (run row30328Orientation.signs 24 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672)) = box30328_2_gram93_run32 := by decide +kernel

private theorem box30328_2_gram93_run : box30328_2_gram92_left.bind (run row30328Orientation.signs 56 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672b052b271a051a1b072a0ba70a670b0a5a0726072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_2_gram93_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672b052b271a051a1b072a0ba70a670b0a5a0726072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_2_gram93_run0_eq (box30328_2_gram93_run32_eq)

def box30328_2_gram93 : Tree 12 := .close 56 0x10b77196917671a597a2b0a29172617271b061b097a075a072a0a270b1702170712021ba92a672b571a5b0a590a2a672b052b271a051a1b072a0ba70a670b0a5a0726072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_2_gram93_checked : box30328_2_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram93_run (by decide +kernel)

private def box30328_2_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram92_right.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_2_gram94_run0 : Option (Grid 12) := box30328_2_gram94_run0Rows.map Grid.ofRows
private theorem box30328_2_gram94_run0_eq : (box30328_2_gram92_right.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a072a05172b5a1b5b2a572a5ba75)) = box30328_2_gram94_run0 := by decide +kernel

private theorem box30328_2_gram94_run : box30328_2_gram92_right.bind (run row30328Orientation.signs 11 0xa07272a0a07272a0a072a05172b5a1b5b2a572a5ba75) = box30328_2_gram94_run0 :=
  box30328_2_gram94_run0_eq

private def box30328_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram94_run0 0 0 0 5 (133219048460435) false).map Grid.toRows)
private def box30328_2_gram94_left : Option (Grid 12) := box30328_2_gram94_leftRows.map Grid.ofRows
private theorem box30328_2_gram94_left_eq : splitChild? row30328Orientation.signs box30328_2_gram94_run0 0 0 0 5 (133219048460435) false = box30328_2_gram94_left := by decide +kernel

private def box30328_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram94_run0 0 0 0 5 (133219048460435) true).map Grid.toRows)
private def box30328_2_gram94_right : Option (Grid 12) := box30328_2_gram94_rightRows.map Grid.ofRows
private theorem box30328_2_gram94_right_eq : splitChild? row30328Orientation.signs box30328_2_gram94_run0 0 0 0 5 (133219048460435) true = box30328_2_gram94_right := by decide +kernel

private def box30328_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram94_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051))).map Grid.toRows)
private def box30328_2_gram95_run0 : Option (Grid 12) := box30328_2_gram95_run0Rows.map Grid.ofRows
private theorem box30328_2_gram95_run0_eq : (box30328_2_gram94_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051)) = box30328_2_gram95_run0 := by decide +kernel

private theorem box30328_2_gram95_run : box30328_2_gram94_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051) = box30328_2_gram95_run0 :=
  box30328_2_gram95_run0_eq

def box30328_2_gram95 : Tree 12 := .close 7 0x70b5b075b052b210b0a7b052a051
private theorem box30328_2_gram95_checked : box30328_2_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram95_run (by decide +kernel)

private def box30328_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram94_right.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b2512150))).map Grid.toRows)
private def box30328_2_gram96_run0 : Option (Grid 12) := box30328_2_gram96_run0Rows.map Grid.ofRows
private theorem box30328_2_gram96_run0_eq : (box30328_2_gram94_right.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b2512150)) = box30328_2_gram96_run0 := by decide +kernel

private theorem box30328_2_gram96_run : box30328_2_gram94_right.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b2512150) = box30328_2_gram96_run0 :=
  box30328_2_gram96_run0_eq

def box30328_2_gram96 : Tree 12 := .close 17 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b2512150
private theorem box30328_2_gram96_checked : box30328_2_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram94_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram96_run (by decide +kernel)

def box30328_2_gram94 : Tree 12 := .split 11 0xa07272a0a07272a0a072a05172b5a1b5b2a572a5ba75 0 5 (133219048460435) box30328_2_gram95 box30328_2_gram96
private theorem box30328_2_gram94_checked : box30328_2_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram92_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram94_run box30328_2_gram94_left_eq box30328_2_gram94_right_eq box30328_2_gram95_checked box30328_2_gram96_checked

def box30328_2_gram92 : Tree 12 := .split 0 0x0 5 7 (-158296614247601) box30328_2_gram93 box30328_2_gram94
theorem box30328_2_gram92_checked : box30328_2_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram91_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram92_run box30328_2_gram92_left_eq box30328_2_gram92_right_eq box30328_2_gram93_checked box30328_2_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
