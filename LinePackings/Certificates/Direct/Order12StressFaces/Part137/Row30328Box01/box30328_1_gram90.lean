module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_1_gram90_run : box30328_1_gram89_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram89_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram89_left

private def box30328_1_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_left 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram90_left : Option (Grid 12) := box30328_1_gram90_leftRows.map Grid.ofRows
private theorem box30328_1_gram90_left_eq : splitChild? row30328Orientation.signs box30328_1_gram89_left 0 0 5 7 (-157934932433951) false = box30328_1_gram90_left := by decide +kernel

private def box30328_1_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram89_left 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram90_right : Option (Grid 12) := box30328_1_gram90_rightRows.map Grid.ofRows
private theorem box30328_1_gram90_right_eq : splitChild? row30328Orientation.signs box30328_1_gram89_left 0 0 5 7 (-157934932433951) true = box30328_1_gram90_right := by decide +kernel

private def box30328_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram90_left.bind (run row30328Orientation.signs 32 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170a150a12050a792a672b571a570a2a672a072b052b271a05172a0a6702170a120712072b5b2a5a072607272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram91_run0 : Option (Grid 12) := box30328_1_gram91_run0Rows.map Grid.ofRows
private theorem box30328_1_gram91_run0_eq : (box30328_1_gram90_left.bind (run row30328Orientation.signs 32 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170a150a12050a792a672b571a570a2a672a072b052b271a05172a0a6702170a120712072b5b2a5a072607272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_1_gram91_run0 := by decide +kernel

private def box30328_1_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram91_run0.bind (run row30328Orientation.signs 29 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170))).map Grid.toRows)
private def box30328_1_gram91_run32 : Option (Grid 12) := box30328_1_gram91_run32Rows.map Grid.ofRows
private theorem box30328_1_gram91_run32_eq : (box30328_1_gram91_run0.bind (run row30328Orientation.signs 29 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170)) = box30328_1_gram91_run32 := by decide +kernel

private theorem box30328_1_gram91_run : box30328_1_gram90_left.bind (run row30328Orientation.signs 61 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170a150a12050a792a672b571a570a2a672a072b052b271a05172a0a6702170a120712072b5b2a5a072607272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_1_gram91_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170a150a12050a792a672b571a570a2a672a072b052b271a05172a0a6702170a120712072b5b2a5a072607272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75 box30328_1_gram91_run0_eq (box30328_1_gram91_run32_eq)

def box30328_1_gram91 : Tree 12 := .close 61 0x9762927171b097a072a0a270b1702170712021ba90a79276907672b571a5b0a597a2b0a290a270a2a0726072b271a051ba2172a0ba70a2702170a150a12050a792a672b571a570a2a672a072b052b271a05172a0a6702170a120712072b5b2a5a072607272a0ba7071a5b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_1_gram91_checked : box30328_1_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram91_run (by decide +kernel)

private def box30328_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram90_right.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram92_run0 : Option (Grid 12) := box30328_1_gram92_run0Rows.map Grid.ofRows
private theorem box30328_1_gram92_run0_eq : (box30328_1_gram90_right.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a05172b5a1b5b2a5ba75)) = box30328_1_gram92_run0 := by decide +kernel

private theorem box30328_1_gram92_run : box30328_1_gram90_right.bind (run row30328Orientation.signs 9 0xa07272a0a07272a0a05172b5a1b5b2a5ba75) = box30328_1_gram92_run0 :=
  box30328_1_gram92_run0_eq

private def box30328_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram92_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram92_left : Option (Grid 12) := box30328_1_gram92_leftRows.map Grid.ofRows
private theorem box30328_1_gram92_left_eq : splitChild? row30328Orientation.signs box30328_1_gram92_run0 0 0 0 5 (132902723294452) false = box30328_1_gram92_left := by decide +kernel

private def box30328_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram92_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram92_right : Option (Grid 12) := box30328_1_gram92_rightRows.map Grid.ofRows
private theorem box30328_1_gram92_right_eq : splitChild? row30328Orientation.signs box30328_1_gram92_run0 0 0 0 5 (132902723294452) true = box30328_1_gram92_right := by decide +kernel

private def box30328_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram92_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051))).map Grid.toRows)
private def box30328_1_gram93_run0 : Option (Grid 12) := box30328_1_gram93_run0Rows.map Grid.ofRows
private theorem box30328_1_gram93_run0_eq : (box30328_1_gram92_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051)) = box30328_1_gram93_run0 := by decide +kernel

private theorem box30328_1_gram93_run : box30328_1_gram92_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051) = box30328_1_gram93_run0 :=
  box30328_1_gram93_run0_eq

def box30328_1_gram93 : Tree 12 := .close 7 0x70b5b075b052b210b0a7b052a051
private theorem box30328_1_gram93_checked : box30328_1_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram93_run (by decide +kernel)

private def box30328_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram92_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150))).map Grid.toRows)
private def box30328_1_gram94_run0 : Option (Grid 12) := box30328_1_gram94_run0Rows.map Grid.ofRows
private theorem box30328_1_gram94_run0_eq : (box30328_1_gram92_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150)) = box30328_1_gram94_run0 := by decide +kernel

private theorem box30328_1_gram94_run : box30328_1_gram92_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150) = box30328_1_gram94_run0 :=
  box30328_1_gram94_run0_eq

def box30328_1_gram94 : Tree 12 := .close 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150
private theorem box30328_1_gram94_checked : box30328_1_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram94_run (by decide +kernel)

def box30328_1_gram92 : Tree 12 := .split 9 0xa07272a0a07272a0a05172b5a1b5b2a5ba75 0 5 (132902723294452) box30328_1_gram93 box30328_1_gram94
private theorem box30328_1_gram92_checked : box30328_1_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram92_run box30328_1_gram92_left_eq box30328_1_gram92_right_eq box30328_1_gram93_checked box30328_1_gram94_checked

def box30328_1_gram90 : Tree 12 := .split 0 0x0 5 7 (-157934932433951) box30328_1_gram91 box30328_1_gram92
theorem box30328_1_gram90_checked : box30328_1_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram90_run box30328_1_gram90_left_eq box30328_1_gram90_right_eq box30328_1_gram91_checked box30328_1_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
