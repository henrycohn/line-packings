module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram469_run : box30328_31_gram468_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram468_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram468_left

private def box30328_31_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram468_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram469_left : Option (Grid 12) := box30328_31_gram469_leftRows.map Grid.ofRows
private theorem box30328_31_gram469_left_eq : splitChild? row30328Orientation.signs box30328_31_gram468_left 0 0 5 7 (-150627160340864) false = box30328_31_gram469_left := by decide +kernel

private def box30328_31_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram468_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram469_right : Option (Grid 12) := box30328_31_gram469_rightRows.map Grid.ofRows
private theorem box30328_31_gram469_right_eq : splitChild? row30328Orientation.signs box30328_31_gram468_left 0 0 5 7 (-150627160340864) true = box30328_31_gram469_right := by decide +kernel

private def box30328_31_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram469_left.bind (run row30328Orientation.signs 32 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram470_run0 : Option (Grid 12) := box30328_31_gram470_run0Rows.map Grid.ofRows
private theorem box30328_31_gram470_run0_eq : (box30328_31_gram469_left.bind (run row30328Orientation.signs 32 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75)) = box30328_31_gram470_run0 := by decide +kernel

private def box30328_31_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram470_run0.bind (run row30328Orientation.signs 32 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120))).map Grid.toRows)
private def box30328_31_gram470_run32 : Option (Grid 12) := box30328_31_gram470_run32Rows.map Grid.ofRows
private theorem box30328_31_gram470_run32_eq : (box30328_31_gram470_run0.bind (run row30328Orientation.signs 32 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120)) = box30328_31_gram470_run32 := by decide +kernel

private def box30328_31_gram470_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram470_run32.bind (run row30328Orientation.signs 25 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a072))).map Grid.toRows)
private def box30328_31_gram470_run64 : Option (Grid 12) := box30328_31_gram470_run64Rows.map Grid.ofRows
private theorem box30328_31_gram470_run64_eq : (box30328_31_gram470_run32.bind (run row30328Orientation.signs 25 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a072)) = box30328_31_gram470_run64 := by decide +kernel

private theorem box30328_31_gram470_run : box30328_31_gram469_left.bind (run row30328Orientation.signs 89 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75) = box30328_31_gram470_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 box30328_31_gram470_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120 box30328_31_gram470_run32_eq (box30328_31_gram470_run64_eq))

private def box30328_31_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram470_run64 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram470_left : Option (Grid 12) := box30328_31_gram470_leftRows.map Grid.ofRows
private theorem box30328_31_gram470_left_eq : splitChild? row30328Orientation.signs box30328_31_gram470_run64 0 0 0 5 (131267027983804) false = box30328_31_gram470_left := by decide +kernel

private def box30328_31_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram470_run64 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram470_right : Option (Grid 12) := box30328_31_gram470_rightRows.map Grid.ofRows
private theorem box30328_31_gram470_right_eq : splitChild? row30328Orientation.signs box30328_31_gram470_run64 0 0 0 5 (131267027983804) true = box30328_31_gram470_right := by decide +kernel

private def box30328_31_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram470_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_31_gram471_run0 : Option (Grid 12) := box30328_31_gram471_run0Rows.map Grid.ofRows
private theorem box30328_31_gram471_run0_eq : (box30328_31_gram470_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_31_gram471_run0 := by decide +kernel

private theorem box30328_31_gram471_run : box30328_31_gram470_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_31_gram471_run0 :=
  box30328_31_gram471_run0_eq

def box30328_31_gram471 : Tree 12 := .close 3 0x217072507150
private theorem box30328_31_gram471_checked : box30328_31_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram470_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram471_run (by decide +kernel)

private def box30328_31_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram470_right.bind (run row30328Orientation.signs 30 0x8076768560758765708365738073865353828572637287528052605287327632853265327210321063b865878276825353828672873272a0b3702150))).map Grid.toRows)
private def box30328_31_gram472_run0 : Option (Grid 12) := box30328_31_gram472_run0Rows.map Grid.ofRows
private theorem box30328_31_gram472_run0_eq : (box30328_31_gram470_right.bind (run row30328Orientation.signs 30 0x8076768560758765708365738073865353828572637287528052605287327632853265327210321063b865878276825353828672873272a0b3702150)) = box30328_31_gram472_run0 := by decide +kernel

private theorem box30328_31_gram472_run : box30328_31_gram470_right.bind (run row30328Orientation.signs 30 0x8076768560758765708365738073865353828572637287528052605287327632853265327210321063b865878276825353828672873272a0b3702150) = box30328_31_gram472_run0 :=
  box30328_31_gram472_run0_eq

def box30328_31_gram472 : Tree 12 := .close 30 0x8076768560758765708365738073865353828572637287528052605287327632853265327210321063b865878276825353828672873272a0b3702150
private theorem box30328_31_gram472_checked : box30328_31_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram470_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram472_run (by decide +kernel)

def box30328_31_gram470 : Tree 12 := .split 89 0x82b68653825363725320321063b853b78673827363a26372a07265b0b3a072a032a0317031b7a2b5b27587656572a372a0726072b07171b0b3a072a032a0a2b5b1a5b275a175a372a072b071327071207210a2b572b571a5b275b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7b052a051a1b5b2a5ba75 0 5 (131267027983804) box30328_31_gram471 box30328_31_gram472
private theorem box30328_31_gram470_checked : box30328_31_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram469_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram470_run box30328_31_gram470_left_eq box30328_31_gram470_right_eq box30328_31_gram471_checked box30328_31_gram472_checked

private def box30328_31_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram469_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75))).map Grid.toRows)
private def box30328_31_gram473_run0 : Option (Grid 12) := box30328_31_gram473_run0Rows.map Grid.ofRows
private theorem box30328_31_gram473_run0_eq : (box30328_31_gram469_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75)) = box30328_31_gram473_run0 := by decide +kernel

private theorem box30328_31_gram473_run : box30328_31_gram469_right.bind (run row30328Orientation.signs 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75) = box30328_31_gram473_run0 :=
  box30328_31_gram473_run0_eq

def box30328_31_gram473 : Tree 12 := .close 9 0x70a5a075a051a120a0b7a0b5b052b2a6ba75
private theorem box30328_31_gram473_checked : box30328_31_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram469_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram473_run (by decide +kernel)

def box30328_31_gram469 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram470 box30328_31_gram473
theorem box30328_31_gram469_checked : box30328_31_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram468_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram469_run box30328_31_gram469_left_eq box30328_31_gram469_right_eq box30328_31_gram470_checked box30328_31_gram473_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
