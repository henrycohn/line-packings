module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

/-! # Gram checks for row 27141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram22_right.bind (run row27141Orientation.signs 14 0x32505263325063406410631032105261506150412160614054616041))).map Grid.toRows)
private def box27141_9_gram58_run0 : Option (Grid 12) := box27141_9_gram58_run0Rows.map Grid.ofRows
private theorem box27141_9_gram58_run0_eq : (box27141_9_gram22_right.bind (run row27141Orientation.signs 14 0x32505263325063406410631032105261506150412160614054616041)) = box27141_9_gram58_run0 := by decide +kernel

private theorem box27141_9_gram58_run : box27141_9_gram22_right.bind (run row27141Orientation.signs 14 0x32505263325063406410631032105261506150412160614054616041) = box27141_9_gram58_run0 :=
  box27141_9_gram58_run0_eq

private def box27141_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram58_run0 0 0 4 6 (-45932222504440) false).map Grid.toRows)
private def box27141_9_gram58_left : Option (Grid 12) := box27141_9_gram58_leftRows.map Grid.ofRows
private theorem box27141_9_gram58_left_eq : splitChild? row27141Orientation.signs box27141_9_gram58_run0 0 0 4 6 (-45932222504440) false = box27141_9_gram58_left := by decide +kernel

private def box27141_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram58_run0 0 0 4 6 (-45932222504440) true).map Grid.toRows)
private def box27141_9_gram58_right : Option (Grid 12) := box27141_9_gram58_rightRows.map Grid.ofRows
private theorem box27141_9_gram58_right_eq : splitChild? row27141Orientation.signs box27141_9_gram58_run0 0 0 4 6 (-45932222504440) true = box27141_9_gram58_right := by decide +kernel

private def box27141_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram58_left.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_9_gram59_run0 : Option (Grid 12) := box27141_9_gram59_run0Rows.map Grid.ofRows
private theorem box27141_9_gram59_run0_eq : (box27141_9_gram58_left.bind (run row27141Orientation.signs 1 0x6041)) = box27141_9_gram59_run0 := by decide +kernel

private theorem box27141_9_gram59_run : box27141_9_gram58_left.bind (run row27141Orientation.signs 1 0x6041) = box27141_9_gram59_run0 :=
  box27141_9_gram59_run0_eq

def box27141_9_gram59 : Tree 12 := .close 1 0x6041
private theorem box27141_9_gram59_checked : box27141_9_gram59.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram59_run (by decide +kernel)

private def box27141_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram58_right.bind (run row27141Orientation.signs 4 0x76a2a263a6536340))).map Grid.toRows)
private def box27141_9_gram60_run0 : Option (Grid 12) := box27141_9_gram60_run0Rows.map Grid.ofRows
private theorem box27141_9_gram60_run0_eq : (box27141_9_gram58_right.bind (run row27141Orientation.signs 4 0x76a2a263a6536340)) = box27141_9_gram60_run0 := by decide +kernel

private theorem box27141_9_gram60_run : box27141_9_gram58_right.bind (run row27141Orientation.signs 4 0x76a2a263a6536340) = box27141_9_gram60_run0 :=
  box27141_9_gram60_run0_eq

private def box27141_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram60_run0 0 0 1 6 (179715302064228) false).map Grid.toRows)
private def box27141_9_gram60_left : Option (Grid 12) := box27141_9_gram60_leftRows.map Grid.ofRows
private theorem box27141_9_gram60_left_eq : splitChild? row27141Orientation.signs box27141_9_gram60_run0 0 0 1 6 (179715302064228) false = box27141_9_gram60_left := by decide +kernel

private def box27141_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram60_run0 0 0 1 6 (179715302064228) true).map Grid.toRows)
private def box27141_9_gram60_right : Option (Grid 12) := box27141_9_gram60_rightRows.map Grid.ofRows
private theorem box27141_9_gram60_right_eq : splitChild? row27141Orientation.signs box27141_9_gram60_run0 0 0 1 6 (179715302064228) true = box27141_9_gram60_right := by decide +kernel

private def box27141_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram60_left.bind (run row27141Orientation.signs 32 0x70646072746270626051504174a054a04250764074a6706450a3a072706274a0764074a6a2767064a07270627032764074a673a6a276a2635263a653706276325341325073205410706250413250a3645263546150616341))).map Grid.toRows)
private def box27141_9_gram61_run0 : Option (Grid 12) := box27141_9_gram61_run0Rows.map Grid.ofRows
private theorem box27141_9_gram61_run0_eq : (box27141_9_gram60_left.bind (run row27141Orientation.signs 32 0x70646072746270626051504174a054a04250764074a6706450a3a072706274a0764074a6a2767064a07270627032764074a673a6a276a2635263a653706276325341325073205410706250413250a3645263546150616341)) = box27141_9_gram61_run0 := by decide +kernel

private def box27141_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram61_run0.bind (run row27141Orientation.signs 12 0x70646072746270626051504174a054a04250764074a67064))).map Grid.toRows)
private def box27141_9_gram61_run32 : Option (Grid 12) := box27141_9_gram61_run32Rows.map Grid.ofRows
private theorem box27141_9_gram61_run32_eq : (box27141_9_gram61_run0.bind (run row27141Orientation.signs 12 0x70646072746270626051504174a054a04250764074a67064)) = box27141_9_gram61_run32 := by decide +kernel

private theorem box27141_9_gram61_run : box27141_9_gram60_left.bind (run row27141Orientation.signs 44 0x70646072746270626051504174a054a04250764074a6706450a3a072706274a0764074a6a2767064a07270627032764074a673a6a276a2635263a653706276325341325073205410706250413250a3645263546150616341) = box27141_9_gram61_run32 :=
  run_from_eq row27141Orientation.signs 32 12 0x70646072746270626051504174a054a04250764074a6706450a3a072706274a0764074a6a2767064a07270627032764074a673a6a276a2635263a653706276325341325073205410706250413250a3645263546150616341 box27141_9_gram61_run0_eq (box27141_9_gram61_run32_eq)

def box27141_9_gram61 : Tree 12 := .close 44 0x70646072746270626051504174a054a04250764074a6706450a3a072706274a0764074a6a2767064a07270627032764074a673a6a276a2635263a653706276325341325073205410706250413250a3645263546150616341
private theorem box27141_9_gram61_checked : box27141_9_gram61.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram61_run (by decide +kernel)

private def box27141_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram60_right.bind (run row27141Orientation.signs 1 0x6041))).map Grid.toRows)
private def box27141_9_gram62_run0 : Option (Grid 12) := box27141_9_gram62_run0Rows.map Grid.ofRows
private theorem box27141_9_gram62_run0_eq : (box27141_9_gram60_right.bind (run row27141Orientation.signs 1 0x6041)) = box27141_9_gram62_run0 := by decide +kernel

private theorem box27141_9_gram62_run : box27141_9_gram60_right.bind (run row27141Orientation.signs 1 0x6041) = box27141_9_gram62_run0 :=
  box27141_9_gram62_run0_eq

def box27141_9_gram62 : Tree 12 := .close 1 0x6041
private theorem box27141_9_gram62_checked : box27141_9_gram62.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram62_run (by decide +kernel)

def box27141_9_gram60 : Tree 12 := .split 4 0x76a2a263a6536340 1 6 (179715302064228) box27141_9_gram61 box27141_9_gram62
private theorem box27141_9_gram60_checked : box27141_9_gram60.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram60_run box27141_9_gram60_left_eq box27141_9_gram60_right_eq box27141_9_gram61_checked box27141_9_gram62_checked

def box27141_9_gram58 : Tree 12 := .split 14 0x32505263325063406410631032105261506150412160614054616041 4 6 (-45932222504440) box27141_9_gram59 box27141_9_gram60
theorem box27141_9_gram58_checked : box27141_9_gram58.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram58_run box27141_9_gram58_left_eq box27141_9_gram58_right_eq box27141_9_gram59_checked box27141_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
