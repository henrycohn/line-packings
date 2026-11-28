module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box9409_1_start : Option (Grid 12) := box9409_1_startRows.map Grid.ofRows
private theorem box9409_1_start_eq : (some (angleStart row9409Pattern row9409Cuts (204157319045446, 204526754952379))) = box9409_1_start := by decide +kernel

private def box9409_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_start.bind (run row9409Orientation.signs 32 0x82a68642403143808240431082a6864240314380431082a6864240314380824043104031438043108241403143802130431081434031438032404310403143804310403143804310403143804310403143804310a2b6b276402132702140))).map Grid.toRows)
private def box9409_1_gram0_run0 : Option (Grid 12) := box9409_1_gram0_run0Rows.map Grid.ofRows
private theorem box9409_1_gram0_run0_eq : (box9409_1_start.bind (run row9409Orientation.signs 32 0x82a68642403143808240431082a6864240314380431082a6864240314380824043104031438043108241403143802130431081434031438032404310403143804310403143804310403143804310403143804310a2b6b276402132702140)) = box9409_1_gram0_run0 := by decide +kernel

private def box9409_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram0_run0.bind (run row9409Orientation.signs 15 0x82a68642403143808240431082a6864240314380431082a6864240314380))).map Grid.toRows)
private def box9409_1_gram0_run32 : Option (Grid 12) := box9409_1_gram0_run32Rows.map Grid.ofRows
private theorem box9409_1_gram0_run32_eq : (box9409_1_gram0_run0.bind (run row9409Orientation.signs 15 0x82a68642403143808240431082a6864240314380431082a6864240314380)) = box9409_1_gram0_run32 := by decide +kernel

private theorem box9409_1_gram0_run : box9409_1_start.bind (run row9409Orientation.signs 47 0x82a68642403143808240431082a6864240314380431082a6864240314380824043104031438043108241403143802130431081434031438032404310403143804310403143804310403143804310403143804310a2b6b276402132702140) = box9409_1_gram0_run32 :=
  run_from_eq row9409Orientation.signs 32 15 0x82a68642403143808240431082a6864240314380431082a6864240314380824043104031438043108241403143802130431081434031438032404310403143804310403143804310403143804310403143804310a2b6b276402132702140 box9409_1_gram0_run0_eq (box9409_1_gram0_run32_eq)

private def box9409_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_1_gram0_run32 0 0 5 6 (109603744591009) false).map Grid.toRows)
private def box9409_1_gram0_left : Option (Grid 12) := box9409_1_gram0_leftRows.map Grid.ofRows
private theorem box9409_1_gram0_left_eq : splitChild? row9409Orientation.signs box9409_1_gram0_run32 0 0 5 6 (109603744591009) false = box9409_1_gram0_left := by decide +kernel

private def box9409_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_1_gram0_run32 0 0 5 6 (109603744591009) true).map Grid.toRows)
private def box9409_1_gram0_right : Option (Grid 12) := box9409_1_gram0_rightRows.map Grid.ofRows
private theorem box9409_1_gram0_right_eq : splitChild? row9409Orientation.signs box9409_1_gram0_run32 0 0 5 6 (109603744591009) true = box9409_1_gram0_right := by decide +kernel

private def box9409_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram0_left.bind (run row9409Orientation.signs 32 0x428082a64082864280424280824082a6429586424031432182402130321092a882a62184814386424031438082402130431082a6a265864240314380824032404310))).map Grid.toRows)
private def box9409_1_gram1_run0 : Option (Grid 12) := box9409_1_gram1_run0Rows.map Grid.ofRows
private theorem box9409_1_gram1_run0_eq : (box9409_1_gram0_left.bind (run row9409Orientation.signs 32 0x428082a64082864280424280824082a6429586424031432182402130321092a882a62184814386424031438082402130431082a6a265864240314380824032404310)) = box9409_1_gram1_run0 := by decide +kernel

private def box9409_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram1_run0.bind (run row9409Orientation.signs 1 0x4280))).map Grid.toRows)
private def box9409_1_gram1_run32 : Option (Grid 12) := box9409_1_gram1_run32Rows.map Grid.ofRows
private theorem box9409_1_gram1_run32_eq : (box9409_1_gram1_run0.bind (run row9409Orientation.signs 1 0x4280)) = box9409_1_gram1_run32 := by decide +kernel

private theorem box9409_1_gram1_run : box9409_1_gram0_left.bind (run row9409Orientation.signs 33 0x428082a64082864280424280824082a6429586424031432182402130321092a882a62184814386424031438082402130431082a6a265864240314380824032404310) = box9409_1_gram1_run32 :=
  run_from_eq row9409Orientation.signs 32 1 0x428082a64082864280424280824082a6429586424031432182402130321092a882a62184814386424031438082402130431082a6a265864240314380824032404310 box9409_1_gram1_run0_eq (box9409_1_gram1_run32_eq)

def box9409_1_gram1 : Tree 12 := .close 33 0x428082a64082864280424280824082a6429586424031432182402130321092a882a62184814386424031438082402130431082a6a265864240314380824032404310
private theorem box9409_1_gram1_checked : box9409_1_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box9409_1_gram1_run (by decide +kernel)

private def box9409_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram0_right.bind (run row9409Orientation.signs 3 0x96a5b4657465))).map Grid.toRows)
private def box9409_1_gram2_run0 : Option (Grid 12) := box9409_1_gram2_run0Rows.map Grid.ofRows
private theorem box9409_1_gram2_run0_eq : (box9409_1_gram0_right.bind (run row9409Orientation.signs 3 0x96a5b4657465)) = box9409_1_gram2_run0 := by decide +kernel

private theorem box9409_1_gram2_run : box9409_1_gram0_right.bind (run row9409Orientation.signs 3 0x96a5b4657465) = box9409_1_gram2_run0 :=
  box9409_1_gram2_run0_eq

private def box9409_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_1_gram2_run0 0 0 6 9 (-84515233052348) false).map Grid.toRows)
private def box9409_1_gram2_left : Option (Grid 12) := box9409_1_gram2_leftRows.map Grid.ofRows
private theorem box9409_1_gram2_left_eq : splitChild? row9409Orientation.signs box9409_1_gram2_run0 0 0 6 9 (-84515233052348) false = box9409_1_gram2_left := by decide +kernel

private def box9409_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_1_gram2_run0 0 0 6 9 (-84515233052348) true).map Grid.toRows)
private def box9409_1_gram2_right : Option (Grid 12) := box9409_1_gram2_rightRows.map Grid.ofRows
private theorem box9409_1_gram2_right_eq : splitChild? row9409Orientation.signs box9409_1_gram2_run0 0 0 6 9 (-84515233052348) true = box9409_1_gram2_right := by decide +kernel

private def box9409_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram2_left.bind (run row9409Orientation.signs 15 0x82a9a298a2b682a6b276a2659265657476b974b9a2b6b276769597658642))).map Grid.toRows)
private def box9409_1_gram3_run0 : Option (Grid 12) := box9409_1_gram3_run0Rows.map Grid.ofRows
private theorem box9409_1_gram3_run0_eq : (box9409_1_gram2_left.bind (run row9409Orientation.signs 15 0x82a9a298a2b682a6b276a2659265657476b974b9a2b6b276769597658642)) = box9409_1_gram3_run0 := by decide +kernel

private theorem box9409_1_gram3_run : box9409_1_gram2_left.bind (run row9409Orientation.signs 15 0x82a9a298a2b682a6b276a2659265657476b974b9a2b6b276769597658642) = box9409_1_gram3_run0 :=
  box9409_1_gram3_run0_eq

def box9409_1_gram3 : Tree 12 := .close 15 0x82a9a298a2b682a6b276a2659265657476b974b9a2b6b276769597658642
private theorem box9409_1_gram3_checked : box9409_1_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_1_gram3_run (by decide +kernel)

private def box9409_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_1_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694))).map Grid.toRows)
private def box9409_1_gram4_run0 : Option (Grid 12) := box9409_1_gram4_run0Rows.map Grid.ofRows
private theorem box9409_1_gram4_run0_eq : (box9409_1_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694)) = box9409_1_gram4_run0 := by decide +kernel

private theorem box9409_1_gram4_run : box9409_1_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694) = box9409_1_gram4_run0 :=
  box9409_1_gram4_run0_eq

def box9409_1_gram4 : Tree 12 := .close 5 0x865286a985a682a68694
private theorem box9409_1_gram4_checked : box9409_1_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box9409_1_gram4_run (by decide +kernel)

def box9409_1_gram2 : Tree 12 := .split 3 0x96a5b4657465 6 9 (-84515233052348) box9409_1_gram3 box9409_1_gram4
private theorem box9409_1_gram2_checked : box9409_1_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_1_gram2_run box9409_1_gram2_left_eq box9409_1_gram2_right_eq box9409_1_gram3_checked box9409_1_gram4_checked

def box9409_1_gram0 : Tree 12 := .split 47 0x82a68642403143808240431082a6864240314380431082a6864240314380824043104031438043108241403143802130431081434031438032404310403143804310403143804310403143804310403143804310a2b6b276402132702140 5 6 (109603744591009) box9409_1_gram1 box9409_1_gram2
private theorem box9409_1_gram0_checked : box9409_1_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_1_start = true :=
  Tree.checkToFrom_split_eq box9409_1_gram0_run box9409_1_gram0_left_eq box9409_1_gram0_right_eq box9409_1_gram1_checked box9409_1_gram2_checked

def box9409_1 : CoherenceTree 12 := .box box9409_1_gram0

theorem box9409_1_checked : box9409_1.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box9409_1_gram0)
    box9409_1_start_eq box9409_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
