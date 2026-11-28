module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram293_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_22_gram294_run0 : Option (Grid 12) := box30328_22_gram294_run0Rows.map Grid.ofRows
private theorem box30328_22_gram294_run0_eq : (box30328_22_gram293_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_22_gram294_run0 := by decide +kernel

private theorem box30328_22_gram294_run : box30328_22_gram293_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_22_gram294_run0 :=
  box30328_22_gram294_run0_eq

private def box30328_22_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram294_run0 0 0 5 7 (-187146056203559) false).map Grid.toRows)
private def box30328_22_gram294_left : Option (Grid 12) := box30328_22_gram294_leftRows.map Grid.ofRows
private theorem box30328_22_gram294_left_eq : splitChild? row30328Orientation.signs box30328_22_gram294_run0 0 0 5 7 (-187146056203559) false = box30328_22_gram294_left := by decide +kernel

private def box30328_22_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram294_run0 0 0 5 7 (-187146056203559) true).map Grid.toRows)
private def box30328_22_gram294_right : Option (Grid 12) := box30328_22_gram294_rightRows.map Grid.ofRows
private theorem box30328_22_gram294_right_eq : splitChild? row30328Orientation.signs box30328_22_gram294_run0 0 0 5 7 (-187146056203559) true = box30328_22_gram294_right := by decide +kernel

private def box30328_22_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram294_left.bind (run row30328Orientation.signs 32 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b071b072a0ba70a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67071a5b0a5a672a0726072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram295_run0 : Option (Grid 12) := box30328_22_gram295_run0Rows.map Grid.ofRows
private theorem box30328_22_gram295_run0_eq : (box30328_22_gram294_left.bind (run row30328Orientation.signs 32 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b071b072a0ba70a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67071a5b0a5a672a0726072b052a05172b5a1b5b2a5ba75)) = box30328_22_gram295_run0 := by decide +kernel

private def box30328_22_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram295_run0.bind (run row30328Orientation.signs 32 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b0))).map Grid.toRows)
private def box30328_22_gram295_run32 : Option (Grid 12) := box30328_22_gram295_run32Rows.map Grid.ofRows
private theorem box30328_22_gram295_run32_eq : (box30328_22_gram295_run0.bind (run row30328Orientation.signs 32 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b0)) = box30328_22_gram295_run32 := by decide +kernel

private def box30328_22_gram295_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram295_run32.bind (run row30328Orientation.signs 7 0x762176b072a0a2702170716021ba))).map Grid.toRows)
private def box30328_22_gram295_run64 : Option (Grid 12) := box30328_22_gram295_run64Rows.map Grid.ofRows
private theorem box30328_22_gram295_run64_eq : (box30328_22_gram295_run32.bind (run row30328Orientation.signs 7 0x762176b072a0a2702170716021ba)) = box30328_22_gram295_run64 := by decide +kernel

private theorem box30328_22_gram295_run : box30328_22_gram294_left.bind (run row30328Orientation.signs 71 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b071b072a0ba70a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67071a5b0a5a672a0726072b052a05172b5a1b5b2a5ba75) = box30328_22_gram295_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b071b072a0ba70a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67071a5b0a5a672a0726072b052a05172b5a1b5b2a5ba75 box30328_22_gram295_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b0 box30328_22_gram295_run32_eq (box30328_22_gram295_run64_eq))

def box30328_22_gram295 : Tree 12 := .close 71 0x762176b072a0a2702170716021ba61a9b0a270a2a67291726172a0726072a0b1b071a6b076b0a1b071b097a0b2a072a0ba70a270b17092a690a2a672a0726072b052b271b071a051ba2176b0a1b071b072a0ba70a270b170217021ba92a672b571a5a0726072b052b271b071a051ba21a1b071b072a0a67071a5b0a5a672a0726072b052a05172b5a1b5b2a5ba75
private theorem box30328_22_gram295_checked : box30328_22_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram295_run (by decide +kernel)

private def box30328_22_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram294_right.bind (run row30328Orientation.signs 32 0xa072a2b172b1a0b1a1b071b0b2a072a0ba70b170217072b5a072b052b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_22_gram296_run0 : Option (Grid 12) := box30328_22_gram296_run0Rows.map Grid.ofRows
private theorem box30328_22_gram296_run0_eq : (box30328_22_gram294_right.bind (run row30328Orientation.signs 32 0xa072a2b172b1a0b1a1b071b0b2a072a0ba70b170217072b5a072b052b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75)) = box30328_22_gram296_run0 := by decide +kernel

private def box30328_22_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram296_run0.bind (run row30328Orientation.signs 5 0xa072a2b172b1a0b1a1b0))).map Grid.toRows)
private def box30328_22_gram296_run32 : Option (Grid 12) := box30328_22_gram296_run32Rows.map Grid.ofRows
private theorem box30328_22_gram296_run32_eq : (box30328_22_gram296_run0.bind (run row30328Orientation.signs 5 0xa072a2b172b1a0b1a1b0)) = box30328_22_gram296_run32 := by decide +kernel

private theorem box30328_22_gram296_run : box30328_22_gram294_right.bind (run row30328Orientation.signs 37 0xa072a2b172b1a0b1a1b071b0b2a072a0ba70b170217072b5a072b052b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75) = box30328_22_gram296_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa072a2b172b1a0b1a1b071b0b2a072a0ba70b170217072b5a072b052b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75 box30328_22_gram296_run0_eq (box30328_22_gram296_run32_eq)

def box30328_22_gram296 : Tree 12 := .close 37 0xa072a2b172b1a0b1a1b071b0b2a072a0ba70b170217072b5a072b052b271b071a051a1b071b072a0b170217072b571a5a172a072b052b271b071a051712072b5a1b5b2a571a5b0a5ba75
private theorem box30328_22_gram296_checked : box30328_22_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram296_run (by decide +kernel)

def box30328_22_gram294 : Tree 12 := .split 1 0x72a0 5 7 (-187146056203559) box30328_22_gram295 box30328_22_gram296
theorem box30328_22_gram294_checked : box30328_22_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram293_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram294_run box30328_22_gram294_left_eq box30328_22_gram294_right_eq box30328_22_gram295_checked box30328_22_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
