module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_6_gram82_run : box30328_6_gram81_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram81_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram81_left

private def box30328_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_left 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram82_left : Option (Grid 12) := box30328_6_gram82_leftRows.map Grid.ofRows
private theorem box30328_6_gram82_left_eq : splitChild? row30328Orientation.signs box30328_6_gram81_left 0 0 5 7 (-159776755304081) false = box30328_6_gram82_left := by decide +kernel

private def box30328_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_left 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram82_right : Option (Grid 12) := box30328_6_gram82_rightRows.map Grid.ofRows
private theorem box30328_6_gram82_right_eq : splitChild? row30328Orientation.signs box30328_6_gram81_left 0 0 5 7 (-159776755304081) true = box30328_6_gram82_right := by decide +kernel

private def box30328_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram82_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051712072b5a1b5b2a572a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_6_gram83_run0 : Option (Grid 12) := box30328_6_gram83_run0Rows.map Grid.ofRows
private theorem box30328_6_gram83_run0_eq : (box30328_6_gram82_left.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051712072b5a1b5b2a572a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_6_gram83_run0 := by decide +kernel

private def box30328_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram83_run0.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5))).map Grid.toRows)
private def box30328_6_gram83_run32 : Option (Grid 12) := box30328_6_gram83_run32Rows.map Grid.ofRows
private theorem box30328_6_gram83_run32_eq : (box30328_6_gram83_run0.bind (run row30328Orientation.signs 32 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5)) = box30328_6_gram83_run32 := by decide +kernel

private def box30328_6_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram83_run32.bind (run row30328Orientation.signs 22 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071))).map Grid.toRows)
private def box30328_6_gram83_run64 : Option (Grid 12) := box30328_6_gram83_run64Rows.map Grid.ofRows
private theorem box30328_6_gram83_run64_eq : (box30328_6_gram83_run32.bind (run row30328Orientation.signs 22 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071)) = box30328_6_gram83_run64 := by decide +kernel

private theorem box30328_6_gram83_run : box30328_6_gram82_left.bind (run row30328Orientation.signs 86 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051712072b5a1b5b2a572a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_6_gram83_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051712072b5a1b5b2a572a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_6_gram83_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5 box30328_6_gram83_run32_eq (box30328_6_gram83_run64_eq))

def box30328_6_gram83 : Tree 12 := .close 86 0x9762927176b071b097a072a0a270b170217021ba90a79276907697a2b1a2b0a270a29172a0726072b271b071a051ba21a1b071b097a072a0ba70a2702170712090a750a792a672b571a5b0a590a270a2a672a072b052b271a051a1b072a0ba70a670217092a672b5b2a571a5b0a5a672a0726072b052b271a05172a0ba70a6702170a12071a5a0726072b052a051712072b5a1b5b2a572a0ba70b0a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_6_gram83_checked : box30328_6_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram83_run (by decide +kernel)

private def box30328_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram82_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_6_gram84_run0 : Option (Grid 12) := box30328_6_gram84_run0Rows.map Grid.ofRows
private theorem box30328_6_gram84_run0_eq : (box30328_6_gram82_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75)) = box30328_6_gram84_run0 := by decide +kernel

private theorem box30328_6_gram84_run : box30328_6_gram82_right.bind (run row30328Orientation.signs 6 0xa07272b5a1b5b2a572a5ba75) = box30328_6_gram84_run0 :=
  box30328_6_gram84_run0_eq

private def box30328_6_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram84_run0 0 0 0 5 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram84_left : Option (Grid 12) := box30328_6_gram84_leftRows.map Grid.ofRows
private theorem box30328_6_gram84_left_eq : splitChild? row30328Orientation.signs box30328_6_gram84_run0 0 0 0 5 (134486167441727) false = box30328_6_gram84_left := by decide +kernel

private def box30328_6_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram84_run0 0 0 0 5 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram84_right : Option (Grid 12) := box30328_6_gram84_rightRows.map Grid.ofRows
private theorem box30328_6_gram84_right_eq : splitChild? row30328Orientation.signs box30328_6_gram84_run0 0 0 0 5 (134486167441727) true = box30328_6_gram84_right := by decide +kernel

private def box30328_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram84_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_6_gram85_run0 : Option (Grid 12) := box30328_6_gram85_run0Rows.map Grid.ofRows
private theorem box30328_6_gram85_run0_eq : (box30328_6_gram84_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150)) = box30328_6_gram85_run0 := by decide +kernel

private theorem box30328_6_gram85_run : box30328_6_gram84_left.bind (run row30328Orientation.signs 10 0xa210a0b770b5b075b052b210b0a7b052a0512150) = box30328_6_gram85_run0 :=
  box30328_6_gram85_run0_eq

def box30328_6_gram85 : Tree 12 := .close 10 0xa210a0b770b5b075b052b210b0a7b052a0512150
private theorem box30328_6_gram85_checked : box30328_6_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram85_run (by decide +kernel)

private def box30328_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram84_right.bind (run row30328Orientation.signs 21 0x705171b07150b0a771a5a051a1207120a0b7a072b05272a0b210b0a7a05172b5a152b052a052b2512150))).map Grid.toRows)
private def box30328_6_gram86_run0 : Option (Grid 12) := box30328_6_gram86_run0Rows.map Grid.ofRows
private theorem box30328_6_gram86_run0_eq : (box30328_6_gram84_right.bind (run row30328Orientation.signs 21 0x705171b07150b0a771a5a051a1207120a0b7a072b05272a0b210b0a7a05172b5a152b052a052b2512150)) = box30328_6_gram86_run0 := by decide +kernel

private theorem box30328_6_gram86_run : box30328_6_gram84_right.bind (run row30328Orientation.signs 21 0x705171b07150b0a771a5a051a1207120a0b7a072b05272a0b210b0a7a05172b5a152b052a052b2512150) = box30328_6_gram86_run0 :=
  box30328_6_gram86_run0_eq

def box30328_6_gram86 : Tree 12 := .close 21 0x705171b07150b0a771a5a051a1207120a0b7a072b05272a0b210b0a7a05172b5a152b052a052b2512150
private theorem box30328_6_gram86_checked : box30328_6_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram86_run (by decide +kernel)

def box30328_6_gram84 : Tree 12 := .split 6 0xa07272b5a1b5b2a572a5ba75 0 5 (134486167441727) box30328_6_gram85 box30328_6_gram86
private theorem box30328_6_gram84_checked : box30328_6_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram84_run box30328_6_gram84_left_eq box30328_6_gram84_right_eq box30328_6_gram85_checked box30328_6_gram86_checked

def box30328_6_gram82 : Tree 12 := .split 0 0x0 5 7 (-159776755304081) box30328_6_gram83 box30328_6_gram84
theorem box30328_6_gram82_checked : box30328_6_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram82_run box30328_6_gram82_left_eq box30328_6_gram82_right_eq box30328_6_gram83_checked box30328_6_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
