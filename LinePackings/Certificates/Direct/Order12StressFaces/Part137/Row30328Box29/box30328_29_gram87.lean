module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram59_right.bind (run row30328Orientation.signs 32 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072a05132702170a12072b5b275a072b052b27171207210b0a772b571a5b271a051a120721071a5a072a120721071a5a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_29_gram87_run0 : Option (Grid 12) := box30328_29_gram87_run0Rows.map Grid.ofRows
private theorem box30328_29_gram87_run0_eq : (box30328_29_gram59_right.bind (run row30328Orientation.signs 32 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072a05132702170a12072b5b275a072b052b27171207210b0a772b571a5b271a051a120721071a5a072a120721071a5a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_29_gram87_run0 := by decide +kernel

private def box30328_29_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram87_run0.bind (run row30328Orientation.signs 32 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072))).map Grid.toRows)
private def box30328_29_gram87_run32 : Option (Grid 12) := box30328_29_gram87_run32Rows.map Grid.ofRows
private theorem box30328_29_gram87_run32_eq : (box30328_29_gram87_run0.bind (run row30328Orientation.signs 32 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072)) = box30328_29_gram87_run32 := by decide +kernel

private def box30328_29_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram87_run32.bind (run row30328Orientation.signs 26 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a3726052))).map Grid.toRows)
private def box30328_29_gram87_run64 : Option (Grid 12) := box30328_29_gram87_run64Rows.map Grid.ofRows
private theorem box30328_29_gram87_run64_eq : (box30328_29_gram87_run32.bind (run row30328Orientation.signs 26 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a3726052)) = box30328_29_gram87_run64 := by decide +kernel

private theorem box30328_29_gram87_run : box30328_29_gram59_right.bind (run row30328Orientation.signs 90 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072a05132702170a12072b5b275a072b052b27171207210b0a772b571a5b271a051a120721071a5a072a120721071a5a072a0517120721072b5a1b5b2a571a5ba75) = box30328_29_gram87_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072a05132702170a12072b5b275a072b052b27171207210b0a772b571a5b271a051a120721071a5a072a120721071a5a072a0517120721072b5a1b5b2a571a5ba75 box30328_29_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072 box30328_29_gram87_run32_eq (box30328_29_gram87_run64_eq))

private def box30328_29_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram87_run64 0 0 0 5 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram87_left : Option (Grid 12) := box30328_29_gram87_leftRows.map Grid.ofRows
private theorem box30328_29_gram87_left_eq : splitChild? row30328Orientation.signs box30328_29_gram87_run64 0 0 0 5 (108078129635756) false = box30328_29_gram87_left := by decide +kernel

private def box30328_29_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram87_run64 0 0 0 5 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram87_right : Option (Grid 12) := box30328_29_gram87_rightRows.map Grid.ofRows
private theorem box30328_29_gram87_right_eq : splitChild? row30328Orientation.signs box30328_29_gram87_run64 0 0 0 5 (108078129635756) true = box30328_29_gram87_right := by decide +kernel

private def box30328_29_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram87_left.bind (run row30328Orientation.signs 1 0x7650))).map Grid.toRows)
private def box30328_29_gram88_run0 : Option (Grid 12) := box30328_29_gram88_run0Rows.map Grid.ofRows
private theorem box30328_29_gram88_run0_eq : (box30328_29_gram87_left.bind (run row30328Orientation.signs 1 0x7650)) = box30328_29_gram88_run0 := by decide +kernel

private theorem box30328_29_gram88_run : box30328_29_gram87_left.bind (run row30328Orientation.signs 1 0x7650) = box30328_29_gram88_run0 :=
  box30328_29_gram88_run0_eq

def box30328_29_gram88 : Tree 12 := .close 1 0x7650
private theorem box30328_29_gram88_checked : box30328_29_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram87_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram88_run (by decide +kernel)

private def box30328_29_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram87_right.bind (run row30328Orientation.signs 8 0x76507620728560756052873276326532))).map Grid.toRows)
private def box30328_29_gram89_run0 : Option (Grid 12) := box30328_29_gram89_run0Rows.map Grid.ofRows
private theorem box30328_29_gram89_run0_eq : (box30328_29_gram87_right.bind (run row30328Orientation.signs 8 0x76507620728560756052873276326532)) = box30328_29_gram89_run0 := by decide +kernel

private theorem box30328_29_gram89_run : box30328_29_gram87_right.bind (run row30328Orientation.signs 8 0x76507620728560756052873276326532) = box30328_29_gram89_run0 :=
  box30328_29_gram89_run0_eq

def box30328_29_gram89 : Tree 12 := .close 8 0x76507620728560756052873276326532
private theorem box30328_29_gram89_checked : box30328_29_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram87_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram89_run (by decide +kernel)

def box30328_29_gram87 : Tree 12 := .split 90 0x63b86587b3878276867287328276876586728732653263b882b6865382536372823063205320321086ba53b78073a853a372605265b0b3a0317053203210a8b753b731b787656572a3726072b07165b0b3a071207210321031b7a672a372a0726072b071b3a032a021707120721071a5a372a072a05132702170a12072b5b275a072b052b27171207210b0a772b571a5b271a051a120721071a5a072a120721071a5a072a0517120721072b5a1b5b2a571a5ba75 0 5 (108078129635756) box30328_29_gram88 box30328_29_gram89
theorem box30328_29_gram87_checked : box30328_29_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram59_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram87_run box30328_29_gram87_left_eq box30328_29_gram87_right_eq box30328_29_gram88_checked box30328_29_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
