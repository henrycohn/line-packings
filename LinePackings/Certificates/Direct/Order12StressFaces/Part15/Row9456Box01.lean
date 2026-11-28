module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box9456_1_start : Option (Grid 12) := box9456_1_startRows.map Grid.ofRows
private theorem box9456_1_start_eq : (some (angleStart row9456Pattern row9456Cuts (204526754952379, 204896190859312))) = box9456_1_start := by decide +kernel

private def box9456_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_start.bind (run row9456Orientation.signs 31 0x8241403143802130431076b981434031438032404310403143804310403143804310403143804310321040314380214043104031438072949674a2544021))).map Grid.toRows)
private def box9456_1_gram0_run0 : Option (Grid 12) := box9456_1_gram0_run0Rows.map Grid.ofRows
private theorem box9456_1_gram0_run0_eq : (box9456_1_start.bind (run row9456Orientation.signs 31 0x8241403143802130431076b981434031438032404310403143804310403143804310403143804310321040314380214043104031438072949674a2544021)) = box9456_1_gram0_run0 := by decide +kernel

private theorem box9456_1_gram0_run : box9456_1_start.bind (run row9456Orientation.signs 31 0x8241403143802130431076b981434031438032404310403143804310403143804310403143804310321040314380214043104031438072949674a2544021) = box9456_1_gram0_run0 :=
  box9456_1_gram0_run0_eq

private def box9456_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_1_gram0_run0 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box9456_1_gram0_left : Option (Grid 12) := box9456_1_gram0_leftRows.map Grid.ofRows
private theorem box9456_1_gram0_left_eq : splitChild? row9456Orientation.signs box9456_1_gram0_run0 0 0 5 6 (110324860391599) false = box9456_1_gram0_left := by decide +kernel

private def box9456_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_1_gram0_run0 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box9456_1_gram0_right : Option (Grid 12) := box9456_1_gram0_rightRows.map Grid.ofRows
private theorem box9456_1_gram0_right_eq : splitChild? row9456Orientation.signs box9456_1_gram0_run0 0 0 5 6 (110324860391599) true = box9456_1_gram0_right := by decide +kernel

private def box9456_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram0_left.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b782a62184814386424380824021304310321076b996b7938782a6217486424031438082402130431076b996b772b682a6b2a5a265864240314380824032404310))).map Grid.toRows)
private def box9456_1_gram1_run0 : Option (Grid 12) := box9456_1_gram1_run0Rows.map Grid.ofRows
private theorem box9456_1_gram1_run0_eq : (box9456_1_gram0_left.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b782a62184814386424380824021304310321076b996b7938782a6217486424031438082402130431076b996b772b682a6b2a5a265864240314380824032404310)) = box9456_1_gram1_run0 := by decide +kernel

private def box9456_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram1_run0.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b7))).map Grid.toRows)
private def box9456_1_gram1_run32 : Option (Grid 12) := box9456_1_gram1_run32Rows.map Grid.ofRows
private theorem box9456_1_gram1_run32_eq : (box9456_1_gram1_run0.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b7)) = box9456_1_gram1_run32 := by decide +kernel

private def box9456_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram1_run32.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b2762184879371838073724370438742864281327032403143214380824021303210))).map Grid.toRows)
private def box9456_1_gram1_run64 : Option (Grid 12) := box9456_1_gram1_run64Rows.map Grid.ofRows
private theorem box9456_1_gram1_run64_eq : (box9456_1_gram1_run32.bind (run row9456Orientation.signs 32 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b2762184879371838073724370438742864281327032403143214380824021303210)) = box9456_1_gram1_run64 := by decide +kernel

private def box9456_1_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram1_run64.bind (run row9456Orientation.signs 12 0x428082baa2b882a6b276b864b87372434082b37287428642))).map Grid.toRows)
private def box9456_1_gram1_run96 : Option (Grid 12) := box9456_1_gram1_run96Rows.map Grid.ofRows
private theorem box9456_1_gram1_run96_eq : (box9456_1_gram1_run64.bind (run row9456Orientation.signs 12 0x428082baa2b882a6b276b864b87372434082b37287428642)) = box9456_1_gram1_run96 := by decide +kernel

private theorem box9456_1_gram1_run : box9456_1_gram0_left.bind (run row9456Orientation.signs 108 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b782a62184814386424380824021304310321076b996b7938782a6217486424031438082402130431076b996b772b682a6b2a5a265864240314380824032404310) = box9456_1_gram1_run96 :=
  run_from_eq row9456Orientation.signs 32 76 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b782a62184814386424380824021304310321076b996b7938782a6217486424031438082402130431076b996b772b682a6b2a5a265864240314380824032404310 box9456_1_gram1_run0_eq (run_from_eq row9456Orientation.signs 32 44 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b7 box9456_1_gram1_run32_eq (run_from_eq row9456Orientation.signs 32 12 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b2762184879371838073724370438742864281327032403143214380824021303210 box9456_1_gram1_run64_eq (box9456_1_gram1_run96_eq)))

def box9456_1_gram1 : Tree 12 := .close 108 0x428082baa2b882a6b276b864b87372434082b372874286428042b4327241403143214380428082402130321076b996b7b397938782a6b276218487937183807372437043874286428132703240314321438082402130321076b996b7938782a6218487937243814387428642724140314321438082402130321076b996b7938782a621848764879381438642403143212130321076b996b782a62184814386424380824021304310321076b996b7938782a6217486424031438082402130431076b996b772b682a6b2a5a265864240314380824032404310
private theorem box9456_1_gram1_checked : box9456_1_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box9456_1_gram1_run (by decide +kernel)

private def box9456_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram0_right.bind (run row9456Orientation.signs 17 0x5062b89787b9b8976084b8648793b0628642938782a6b46560848793546286428240))).map Grid.toRows)
private def box9456_1_gram2_run0 : Option (Grid 12) := box9456_1_gram2_run0Rows.map Grid.ofRows
private theorem box9456_1_gram2_run0_eq : (box9456_1_gram0_right.bind (run row9456Orientation.signs 17 0x5062b89787b9b8976084b8648793b0628642938782a6b46560848793546286428240)) = box9456_1_gram2_run0 := by decide +kernel

private theorem box9456_1_gram2_run : box9456_1_gram0_right.bind (run row9456Orientation.signs 17 0x5062b89787b9b8976084b8648793b0628642938782a6b46560848793546286428240) = box9456_1_gram2_run0 :=
  box9456_1_gram2_run0_eq

private def box9456_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_1_gram2_run0 0 0 6 9 (-105177638491964) false).map Grid.toRows)
private def box9456_1_gram2_left : Option (Grid 12) := box9456_1_gram2_leftRows.map Grid.ofRows
private theorem box9456_1_gram2_left_eq : splitChild? row9456Orientation.signs box9456_1_gram2_run0 0 0 6 9 (-105177638491964) false = box9456_1_gram2_left := by decide +kernel

private def box9456_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_1_gram2_run0 0 0 6 9 (-105177638491964) true).map Grid.toRows)
private def box9456_1_gram2_right : Option (Grid 12) := box9456_1_gram2_rightRows.map Grid.ofRows
private theorem box9456_1_gram2_right_eq : splitChild? row9456Orientation.signs box9456_1_gram2_run0 0 0 6 9 (-105177638491964) true = box9456_1_gram2_right := by decide +kernel

private def box9456_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram2_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_1_gram3_run0 : Option (Grid 12) := box9456_1_gram3_run0Rows.map Grid.ofRows
private theorem box9456_1_gram3_run0_eq : (box9456_1_gram2_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_1_gram3_run0 := by decide +kernel

private theorem box9456_1_gram3_run : box9456_1_gram2_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_1_gram3_run0 :=
  box9456_1_gram3_run0_eq

def box9456_1_gram3 : Tree 12 := .close 1 0x9065
private theorem box9456_1_gram3_checked : box9456_1_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box9456_1_gram3_run (by decide +kernel)

private def box9456_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_1_gram2_right.bind (run row9456Orientation.signs 22 0x50848054856250626542548085ba82a66084b864a25450628652654250425480b85085ba85a682a6b4968694))).map Grid.toRows)
private def box9456_1_gram4_run0 : Option (Grid 12) := box9456_1_gram4_run0Rows.map Grid.ofRows
private theorem box9456_1_gram4_run0_eq : (box9456_1_gram2_right.bind (run row9456Orientation.signs 22 0x50848054856250626542548085ba82a66084b864a25450628652654250425480b85085ba85a682a6b4968694)) = box9456_1_gram4_run0 := by decide +kernel

private theorem box9456_1_gram4_run : box9456_1_gram2_right.bind (run row9456Orientation.signs 22 0x50848054856250626542548085ba82a66084b864a25450628652654250425480b85085ba85a682a6b4968694) = box9456_1_gram4_run0 :=
  box9456_1_gram4_run0_eq

def box9456_1_gram4 : Tree 12 := .close 22 0x50848054856250626542548085ba82a66084b864a25450628652654250425480b85085ba85a682a6b4968694
private theorem box9456_1_gram4_checked : box9456_1_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box9456_1_gram4_run (by decide +kernel)

def box9456_1_gram2 : Tree 12 := .split 17 0x5062b89787b9b8976084b8648793b0628642938782a6b46560848793546286428240 6 9 (-105177638491964) box9456_1_gram3 box9456_1_gram4
private theorem box9456_1_gram2_checked : box9456_1_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_1_gram2_run box9456_1_gram2_left_eq box9456_1_gram2_right_eq box9456_1_gram3_checked box9456_1_gram4_checked

def box9456_1_gram0 : Tree 12 := .split 31 0x8241403143802130431076b981434031438032404310403143804310403143804310403143804310321040314380214043104031438072949674a2544021 5 6 (110324860391599) box9456_1_gram1 box9456_1_gram2
private theorem box9456_1_gram0_checked : box9456_1_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_1_start = true :=
  Tree.checkToFrom_split_eq box9456_1_gram0_run box9456_1_gram0_left_eq box9456_1_gram0_right_eq box9456_1_gram1_checked box9456_1_gram2_checked

def box9456_1 : CoherenceTree 12 := .box box9456_1_gram0

theorem box9456_1_checked : box9456_1.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box9456_1_gram0)
    box9456_1_start_eq box9456_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
