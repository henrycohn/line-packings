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
private theorem box30328_0_gram82_run : box30328_0_gram81_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram81_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram81_left

private def box30328_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_left 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram82_left : Option (Grid 12) := box30328_0_gram82_leftRows.map Grid.ofRows
private theorem box30328_0_gram82_left_eq : splitChild? row30328Orientation.signs box30328_0_gram81_left 0 0 5 7 (-157600471973857) false = box30328_0_gram82_left := by decide +kernel

private def box30328_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram81_left 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram82_right : Option (Grid 12) := box30328_0_gram82_rightRows.map Grid.ofRows
private theorem box30328_0_gram82_right_eq : splitChild? row30328Orientation.signs box30328_0_gram81_left 0 0 5 7 (-157600471973857) true = box30328_0_gram82_right := by decide +kernel

private def box30328_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram82_left.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0ba70a270a12092a672b590a270a2a672a072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a672a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram83_run0 : Option (Grid 12) := box30328_0_gram83_run0Rows.map Grid.ofRows
private theorem box30328_0_gram83_run0_eq : (box30328_0_gram82_left.bind (run row30328Orientation.signs 32 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0ba70a270a12092a672b590a270a2a672a072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a672a072b052a05172b5a1b5b2a5ba75)) = box30328_0_gram83_run0 := by decide +kernel

private def box30328_0_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram83_run0.bind (run row30328Orientation.signs 23 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0))).map Grid.toRows)
private def box30328_0_gram83_run32 : Option (Grid 12) := box30328_0_gram83_run32Rows.map Grid.ofRows
private theorem box30328_0_gram83_run32_eq : (box30328_0_gram83_run0.bind (run row30328Orientation.signs 23 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0)) = box30328_0_gram83_run32 := by decide +kernel

private theorem box30328_0_gram83_run : box30328_0_gram82_left.bind (run row30328Orientation.signs 55 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0ba70a270a12092a672b590a270a2a672a072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a672a072b052a05172b5a1b5b2a5ba75) = box30328_0_gram83_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0ba70a270a12092a672b590a270a2a672a072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a672a072b052a05172b5a1b5b2a5ba75 box30328_0_gram83_run0_eq (box30328_0_gram83_run32_eq)

def box30328_0_gram83 : Tree 12 := .close 55 0x972171b097a0b17091702170912021ba90a79276907672b571a5b0a597a2a07260725072b052b271a05175a072a0ba70a270a12092a672b590a270a2a672a072b052b271a05172a02170a120712092a672b5b2a5a07272a0ba7071a5b0a5a672a072b052a05172b5a1b5b2a5ba75
private theorem box30328_0_gram83_checked : box30328_0_gram83.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram83_run (by decide +kernel)

private def box30328_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram82_right.bind (run row30328Orientation.signs 6 0xa07272a0a05172b5a1b5ba75))).map Grid.toRows)
private def box30328_0_gram84_run0 : Option (Grid 12) := box30328_0_gram84_run0Rows.map Grid.ofRows
private theorem box30328_0_gram84_run0_eq : (box30328_0_gram82_right.bind (run row30328Orientation.signs 6 0xa07272a0a05172b5a1b5ba75)) = box30328_0_gram84_run0 := by decide +kernel

private theorem box30328_0_gram84_run : box30328_0_gram82_right.bind (run row30328Orientation.signs 6 0xa07272a0a05172b5a1b5ba75) = box30328_0_gram84_run0 :=
  box30328_0_gram84_run0_eq

private def box30328_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram84_run0 0 0 0 5 (132586579960203) false).map Grid.toRows)
private def box30328_0_gram84_left : Option (Grid 12) := box30328_0_gram84_leftRows.map Grid.ofRows
private theorem box30328_0_gram84_left_eq : splitChild? row30328Orientation.signs box30328_0_gram84_run0 0 0 0 5 (132586579960203) false = box30328_0_gram84_left := by decide +kernel

private def box30328_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram84_run0 0 0 0 5 (132586579960203) true).map Grid.toRows)
private def box30328_0_gram84_right : Option (Grid 12) := box30328_0_gram84_rightRows.map Grid.ofRows
private theorem box30328_0_gram84_right_eq : splitChild? row30328Orientation.signs box30328_0_gram84_run0 0 0 0 5 (132586579960203) true = box30328_0_gram84_right := by decide +kernel

private def box30328_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram84_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051))).map Grid.toRows)
private def box30328_0_gram85_run0 : Option (Grid 12) := box30328_0_gram85_run0Rows.map Grid.ofRows
private theorem box30328_0_gram85_run0_eq : (box30328_0_gram84_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051)) = box30328_0_gram85_run0 := by decide +kernel

private theorem box30328_0_gram85_run : box30328_0_gram84_left.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7b052a051) = box30328_0_gram85_run0 :=
  box30328_0_gram85_run0_eq

def box30328_0_gram85 : Tree 12 := .close 7 0x70b5b075b052b210b0a7b052a051
private theorem box30328_0_gram85_checked : box30328_0_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram85_run (by decide +kernel)

private def box30328_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram84_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150))).map Grid.toRows)
private def box30328_0_gram86_run0 : Option (Grid 12) := box30328_0_gram86_run0Rows.map Grid.ofRows
private theorem box30328_0_gram86_run0_eq : (box30328_0_gram84_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150)) = box30328_0_gram86_run0 := by decide +kernel

private theorem box30328_0_gram86_run : box30328_0_gram84_right.bind (run row30328Orientation.signs 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150) = box30328_0_gram86_run0 :=
  box30328_0_gram86_run0_eq

def box30328_0_gram86 : Tree 12 := .close 18 0xb0a7b075a075b052a051a120b210a0b7b0a7a072a05172a072b5a152b052b251a0512150
private theorem box30328_0_gram86_checked : box30328_0_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram84_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram86_run (by decide +kernel)

def box30328_0_gram84 : Tree 12 := .split 6 0xa07272a0a05172b5a1b5ba75 0 5 (132586579960203) box30328_0_gram85 box30328_0_gram86
private theorem box30328_0_gram84_checked : box30328_0_gram84.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram82_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram84_run box30328_0_gram84_left_eq box30328_0_gram84_right_eq box30328_0_gram85_checked box30328_0_gram86_checked

def box30328_0_gram82 : Tree 12 := .split 0 0x0 5 7 (-157600471973857) box30328_0_gram83 box30328_0_gram84
theorem box30328_0_gram82_checked : box30328_0_gram82.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram81_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram82_run box30328_0_gram82_left_eq box30328_0_gram82_right_eq box30328_0_gram83_checked box30328_0_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
