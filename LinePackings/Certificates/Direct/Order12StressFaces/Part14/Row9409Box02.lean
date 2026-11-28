module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row9409Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9409 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9409_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9409Pattern row9409Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box9409_2_start : Option (Grid 12) := box9409_2_startRows.map Grid.ofRows
private theorem box9409_2_start_eq : (some (angleStart row9409Pattern row9409Cuts (204526754952379, 204896190859312))) = box9409_2_start := by decide +kernel

private def box9409_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_start.bind (run row9409Orientation.signs 32 0x82a6864282a6864240314380824043108241403121308143438032404310403143804310403143804310403143804310403143804310403143804310a2b6b276402132702140))).map Grid.toRows)
private def box9409_2_gram0_run0 : Option (Grid 12) := box9409_2_gram0_run0Rows.map Grid.ofRows
private theorem box9409_2_gram0_run0_eq : (box9409_2_start.bind (run row9409Orientation.signs 32 0x82a6864282a6864240314380824043108241403121308143438032404310403143804310403143804310403143804310403143804310403143804310a2b6b276402132702140)) = box9409_2_gram0_run0 := by decide +kernel

private def box9409_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram0_run0.bind (run row9409Orientation.signs 3 0x82a6864282a6))).map Grid.toRows)
private def box9409_2_gram0_run32 : Option (Grid 12) := box9409_2_gram0_run32Rows.map Grid.ofRows
private theorem box9409_2_gram0_run32_eq : (box9409_2_gram0_run0.bind (run row9409Orientation.signs 3 0x82a6864282a6)) = box9409_2_gram0_run32 := by decide +kernel

private theorem box9409_2_gram0_run : box9409_2_start.bind (run row9409Orientation.signs 35 0x82a6864282a6864240314380824043108241403121308143438032404310403143804310403143804310403143804310403143804310403143804310a2b6b276402132702140) = box9409_2_gram0_run32 :=
  run_from_eq row9409Orientation.signs 32 3 0x82a6864282a6864240314380824043108241403121308143438032404310403143804310403143804310403143804310403143804310403143804310a2b6b276402132702140 box9409_2_gram0_run0_eq (box9409_2_gram0_run32_eq)

private def box9409_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_2_gram0_run32 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box9409_2_gram0_left : Option (Grid 12) := box9409_2_gram0_leftRows.map Grid.ofRows
private theorem box9409_2_gram0_left_eq : splitChild? row9409Orientation.signs box9409_2_gram0_run32 0 0 5 6 (110324860391599) false = box9409_2_gram0_left := by decide +kernel

private def box9409_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_2_gram0_run32 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box9409_2_gram0_right : Option (Grid 12) := box9409_2_gram0_rightRows.map Grid.ofRows
private theorem box9409_2_gram0_right_eq : splitChild? row9409Orientation.signs box9409_2_gram0_run32 0 0 5 6 (110324860391599) true = box9409_2_gram0_right := by decide +kernel

private def box9409_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram0_left.bind (run row9409Orientation.signs 32 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a6218481728642873282402130321082a621848143864240314321438082402130321082a6218481438642403182402130431082a6a265864240314380824032404310))).map Grid.toRows)
private def box9409_2_gram1_run0 : Option (Grid 12) := box9409_2_gram1_run0Rows.map Grid.ofRows
private theorem box9409_2_gram1_run0_eq : (box9409_2_gram0_left.bind (run row9409Orientation.signs 32 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a6218481728642873282402130321082a621848143864240314321438082402130321082a6218481438642403182402130431082a6a265864240314380824032404310)) = box9409_2_gram1_run0 := by decide +kernel

private def box9409_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram1_run0.bind (run row9409Orientation.signs 21 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a62184))).map Grid.toRows)
private def box9409_2_gram1_run32 : Option (Grid 12) := box9409_2_gram1_run32Rows.map Grid.ofRows
private theorem box9409_2_gram1_run32_eq : (box9409_2_gram1_run0.bind (run row9409Orientation.signs 21 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a62184)) = box9409_2_gram1_run32 := by decide +kernel

private theorem box9409_2_gram1_run : box9409_2_gram0_left.bind (run row9409Orientation.signs 53 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a6218481728642873282402130321082a621848143864240314321438082402130321082a6218481438642403182402130431082a6a265864240314380824032404310) = box9409_2_gram1_run32 :=
  run_from_eq row9409Orientation.signs 32 21 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a6218481728642873282402130321082a621848143864240314321438082402130321082a6218481438642403182402130431082a6a265864240314380824032404310 box9409_2_gram1_run0_eq (box9409_2_gram1_run32_eq)

def box9409_2_gram1 : Tree 12 := .close 53 0x428082a6408286428042403143214280824082a686424031438082404031432143802130321082a6218481728642873282402130321082a621848143864240314321438082402130321082a6218481438642403182402130431082a6a265864240314380824032404310
private theorem box9409_2_gram1_checked : box9409_2_gram1.checkToFrom row9409Orientation.signs (fun _ => false) box9409_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box9409_2_gram1_run (by decide +kernel)

private def box9409_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram0_right.bind (run row9409Orientation.signs 4 0x6571b46574655164))).map Grid.toRows)
private def box9409_2_gram2_run0 : Option (Grid 12) := box9409_2_gram2_run0Rows.map Grid.ofRows
private theorem box9409_2_gram2_run0_eq : (box9409_2_gram0_right.bind (run row9409Orientation.signs 4 0x6571b46574655164)) = box9409_2_gram2_run0 := by decide +kernel

private theorem box9409_2_gram2_run : box9409_2_gram0_right.bind (run row9409Orientation.signs 4 0x6571b46574655164) = box9409_2_gram2_run0 :=
  box9409_2_gram2_run0_eq

private def box9409_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_2_gram2_run0 0 0 6 9 (-84372071608005) false).map Grid.toRows)
private def box9409_2_gram2_left : Option (Grid 12) := box9409_2_gram2_leftRows.map Grid.ofRows
private theorem box9409_2_gram2_left_eq : splitChild? row9409Orientation.signs box9409_2_gram2_run0 0 0 6 9 (-84372071608005) false = box9409_2_gram2_left := by decide +kernel

private def box9409_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9409Orientation.signs box9409_2_gram2_run0 0 0 6 9 (-84372071608005) true).map Grid.toRows)
private def box9409_2_gram2_right : Option (Grid 12) := box9409_2_gram2_rightRows.map Grid.ofRows
private theorem box9409_2_gram2_right_eq : splitChild? row9409Orientation.signs box9409_2_gram2_run0 0 0 6 9 (-84372071608005) true = box9409_2_gram2_right := by decide +kernel

private def box9409_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram2_left.bind (run row9409Orientation.signs 8 0x92a8a29882a6a2659265657474b99765))).map Grid.toRows)
private def box9409_2_gram3_run0 : Option (Grid 12) := box9409_2_gram3_run0Rows.map Grid.ofRows
private theorem box9409_2_gram3_run0_eq : (box9409_2_gram2_left.bind (run row9409Orientation.signs 8 0x92a8a29882a6a2659265657474b99765)) = box9409_2_gram3_run0 := by decide +kernel

private theorem box9409_2_gram3_run : box9409_2_gram2_left.bind (run row9409Orientation.signs 8 0x92a8a29882a6a2659265657474b99765) = box9409_2_gram3_run0 :=
  box9409_2_gram3_run0_eq

def box9409_2_gram3 : Tree 12 := .close 8 0x92a8a29882a6a2659265657474b99765
private theorem box9409_2_gram3_checked : box9409_2_gram3.checkToFrom row9409Orientation.signs (fun _ => false) box9409_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box9409_2_gram3_run (by decide +kernel)

private def box9409_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9409_2_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694))).map Grid.toRows)
private def box9409_2_gram4_run0 : Option (Grid 12) := box9409_2_gram4_run0Rows.map Grid.ofRows
private theorem box9409_2_gram4_run0_eq : (box9409_2_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694)) = box9409_2_gram4_run0 := by decide +kernel

private theorem box9409_2_gram4_run : box9409_2_gram2_right.bind (run row9409Orientation.signs 5 0x865286a985a682a68694) = box9409_2_gram4_run0 :=
  box9409_2_gram4_run0_eq

def box9409_2_gram4 : Tree 12 := .close 5 0x865286a985a682a68694
private theorem box9409_2_gram4_checked : box9409_2_gram4.checkToFrom row9409Orientation.signs (fun _ => false) box9409_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box9409_2_gram4_run (by decide +kernel)

def box9409_2_gram2 : Tree 12 := .split 4 0x6571b46574655164 6 9 (-84372071608005) box9409_2_gram3 box9409_2_gram4
private theorem box9409_2_gram2_checked : box9409_2_gram2.checkToFrom row9409Orientation.signs (fun _ => false) box9409_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9409_2_gram2_run box9409_2_gram2_left_eq box9409_2_gram2_right_eq box9409_2_gram3_checked box9409_2_gram4_checked

def box9409_2_gram0 : Tree 12 := .split 35 0x82a6864282a6864240314380824043108241403121308143438032404310403143804310403143804310403143804310403143804310403143804310a2b6b276402132702140 5 6 (110324860391599) box9409_2_gram1 box9409_2_gram2
private theorem box9409_2_gram0_checked : box9409_2_gram0.checkToFrom row9409Orientation.signs (fun _ => false) box9409_2_start = true :=
  Tree.checkToFrom_split_eq box9409_2_gram0_run box9409_2_gram0_left_eq box9409_2_gram0_right_eq box9409_2_gram1_checked box9409_2_gram2_checked

def box9409_2 : CoherenceTree 12 := .box box9409_2_gram0

theorem box9409_2_checked : box9409_2.withAngles row9409Pattern row9409Orientation.signs row9409Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9409Pattern) (s := row9409Orientation.signs) (cuts := row9409Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box9409_2_gram0)
    box9409_2_start_eq box9409_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
