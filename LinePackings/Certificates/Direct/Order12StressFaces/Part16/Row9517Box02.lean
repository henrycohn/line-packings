module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box9517_2_start : Option (Grid 12) := box9517_2_startRows.map Grid.ofRows
private theorem box9517_2_start_eq : (some (angleStart row9517Pattern row9517Cuts (204526754952379, 204896190859312))) = box9517_2_start := by decide +kernel

private def box9517_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_start.bind (run row9517Orientation.signs 32 0x82b686428240824140314380213043108143403143803240431040314380431040314380431040314380431032104031438021404310b2a5ba7570834031438087b34021))).map Grid.toRows)
private def box9517_2_gram0_run0 : Option (Grid 12) := box9517_2_gram0_run0Rows.map Grid.ofRows
private theorem box9517_2_gram0_run0_eq : (box9517_2_start.bind (run row9517Orientation.signs 32 0x82b686428240824140314380213043108143403143803240431040314380431040314380431040314380431032104031438021404310b2a5ba7570834031438087b34021)) = box9517_2_gram0_run0 := by decide +kernel

private def box9517_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram0_run0.bind (run row9517Orientation.signs 2 0x82b68642))).map Grid.toRows)
private def box9517_2_gram0_run32 : Option (Grid 12) := box9517_2_gram0_run32Rows.map Grid.ofRows
private theorem box9517_2_gram0_run32_eq : (box9517_2_gram0_run0.bind (run row9517Orientation.signs 2 0x82b68642)) = box9517_2_gram0_run32 := by decide +kernel

private theorem box9517_2_gram0_run : box9517_2_start.bind (run row9517Orientation.signs 34 0x82b686428240824140314380213043108143403143803240431040314380431040314380431040314380431032104031438021404310b2a5ba7570834031438087b34021) = box9517_2_gram0_run32 :=
  run_from_eq row9517Orientation.signs 32 2 0x82b686428240824140314380213043108143403143803240431040314380431040314380431040314380431032104031438021404310b2a5ba7570834031438087b34021 box9517_2_gram0_run0_eq (box9517_2_gram0_run32_eq)

private def box9517_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_2_gram0_run32 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box9517_2_gram0_left : Option (Grid 12) := box9517_2_gram0_leftRows.map Grid.ofRows
private theorem box9517_2_gram0_left_eq : splitChild? row9517Orientation.signs box9517_2_gram0_run32 0 0 5 6 (110324860391599) false = box9517_2_gram0_left := by decide +kernel

private def box9517_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_2_gram0_run32 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box9517_2_gram0_right : Option (Grid 12) := box9517_2_gram0_rightRows.map Grid.ofRows
private theorem box9517_2_gram0_right_eq : splitChild? row9517Orientation.signs box9517_2_gram0_run32 0 0 5 6 (110324860391599) true = box9517_2_gram0_right := by decide +kernel

private def box9517_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram0_left.bind (run row9517Orientation.signs 32 0x428082b64082864280424031432143804280824082b6864240314321438082402130321082b62184864240314321438082402130321082b621848143864240314321213032102184814321304310321082b6218481438642438082b6b2658642))).map Grid.toRows)
private def box9517_2_gram1_run0 : Option (Grid 12) := box9517_2_gram1_run0Rows.map Grid.ofRows
private theorem box9517_2_gram1_run0_eq : (box9517_2_gram0_left.bind (run row9517Orientation.signs 32 0x428082b64082864280424031432143804280824082b6864240314321438082402130321082b62184864240314321438082402130321082b621848143864240314321213032102184814321304310321082b6218481438642438082b6b2658642)) = box9517_2_gram1_run0 := by decide +kernel

private def box9517_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram1_run0.bind (run row9517Orientation.signs 16 0x428082b64082864280424031432143804280824082b686424031432143808240))).map Grid.toRows)
private def box9517_2_gram1_run32 : Option (Grid 12) := box9517_2_gram1_run32Rows.map Grid.ofRows
private theorem box9517_2_gram1_run32_eq : (box9517_2_gram1_run0.bind (run row9517Orientation.signs 16 0x428082b64082864280424031432143804280824082b686424031432143808240)) = box9517_2_gram1_run32 := by decide +kernel

private theorem box9517_2_gram1_run : box9517_2_gram0_left.bind (run row9517Orientation.signs 48 0x428082b64082864280424031432143804280824082b6864240314321438082402130321082b62184864240314321438082402130321082b621848143864240314321213032102184814321304310321082b6218481438642438082b6b2658642) = box9517_2_gram1_run32 :=
  run_from_eq row9517Orientation.signs 32 16 0x428082b64082864280424031432143804280824082b6864240314321438082402130321082b62184864240314321438082402130321082b621848143864240314321213032102184814321304310321082b6218481438642438082b6b2658642 box9517_2_gram1_run0_eq (box9517_2_gram1_run32_eq)

def box9517_2_gram1 : Tree 12 := .close 48 0x428082b64082864280424031432143804280824082b6864240314321438082402130321082b62184864240314321438082402130321082b621848143864240314321213032102184814321304310321082b6218481438642438082b6b2658642
private theorem box9517_2_gram1_checked : box9517_2_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box9517_2_gram1_run (by decide +kernel)

private def box9517_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram0_right.bind (run row9517Orientation.signs 32 0x506285b682b660848642824082b68642403143808240431082b68642403143808240431082b6864240314380431082b697a5b2a5ba756571756140314380431096b551648642403143804310))).map Grid.toRows)
private def box9517_2_gram2_run0 : Option (Grid 12) := box9517_2_gram2_run0Rows.map Grid.ofRows
private theorem box9517_2_gram2_run0_eq : (box9517_2_gram0_right.bind (run row9517Orientation.signs 32 0x506285b682b660848642824082b68642403143808240431082b68642403143808240431082b6864240314380431082b697a5b2a5ba756571756140314380431096b551648642403143804310)) = box9517_2_gram2_run0 := by decide +kernel

private def box9517_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram2_run0.bind (run row9517Orientation.signs 6 0x506285b682b6608486428240))).map Grid.toRows)
private def box9517_2_gram2_run32 : Option (Grid 12) := box9517_2_gram2_run32Rows.map Grid.ofRows
private theorem box9517_2_gram2_run32_eq : (box9517_2_gram2_run0.bind (run row9517Orientation.signs 6 0x506285b682b6608486428240)) = box9517_2_gram2_run32 := by decide +kernel

private theorem box9517_2_gram2_run : box9517_2_gram0_right.bind (run row9517Orientation.signs 38 0x506285b682b660848642824082b68642403143808240431082b68642403143808240431082b6864240314380431082b697a5b2a5ba756571756140314380431096b551648642403143804310) = box9517_2_gram2_run32 :=
  run_from_eq row9517Orientation.signs 32 6 0x506285b682b660848642824082b68642403143808240431082b68642403143808240431082b6864240314380431082b697a5b2a5ba756571756140314380431096b551648642403143804310 box9517_2_gram2_run0_eq (box9517_2_gram2_run32_eq)

private def box9517_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_2_gram2_run32 0 0 6 9 (-84372071608005) false).map Grid.toRows)
private def box9517_2_gram2_left : Option (Grid 12) := box9517_2_gram2_leftRows.map Grid.ofRows
private theorem box9517_2_gram2_left_eq : splitChild? row9517Orientation.signs box9517_2_gram2_run32 0 0 6 9 (-84372071608005) false = box9517_2_gram2_left := by decide +kernel

private def box9517_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_2_gram2_run32 0 0 6 9 (-84372071608005) true).map Grid.toRows)
private def box9517_2_gram2_right : Option (Grid 12) := box9517_2_gram2_rightRows.map Grid.ofRows
private theorem box9517_2_gram2_right_eq : splitChild? row9517Orientation.signs box9517_2_gram2_run32 0 0 6 9 (-84372071608005) true = box9517_2_gram2_right := by decide +kernel

private def box9517_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram2_left.bind (run row9517Orientation.signs 8 0x82b5b26585628652857075a965a99765))).map Grid.toRows)
private def box9517_2_gram3_run0 : Option (Grid 12) := box9517_2_gram3_run0Rows.map Grid.ofRows
private theorem box9517_2_gram3_run0_eq : (box9517_2_gram2_left.bind (run row9517Orientation.signs 8 0x82b5b26585628652857075a965a99765)) = box9517_2_gram3_run0 := by decide +kernel

private theorem box9517_2_gram3_run : box9517_2_gram2_left.bind (run row9517Orientation.signs 8 0x82b5b26585628652857075a965a99765) = box9517_2_gram3_run0 :=
  box9517_2_gram3_run0_eq

def box9517_2_gram3 : Tree 12 := .close 8 0x82b5b26585628652857075a965a99765
private theorem box9517_2_gram3_checked : box9517_2_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_2_gram3_run (by decide +kernel)

private def box9517_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_2_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694))).map Grid.toRows)
private def box9517_2_gram4_run0 : Option (Grid 12) := box9517_2_gram4_run0Rows.map Grid.ofRows
private theorem box9517_2_gram4_run0_eq : (box9517_2_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694)) = box9517_2_gram4_run0 := by decide +kernel

private theorem box9517_2_gram4_run : box9517_2_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694) = box9517_2_gram4_run0 :=
  box9517_2_gram4_run0_eq

def box9517_2_gram4 : Tree 12 := .close 5 0x865286b985b682b68694
private theorem box9517_2_gram4_checked : box9517_2_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_2_gram4_run (by decide +kernel)

def box9517_2_gram2 : Tree 12 := .split 38 0x506285b682b660848642824082b68642403143808240431082b68642403143808240431082b6864240314380431082b697a5b2a5ba756571756140314380431096b551648642403143804310 6 9 (-84372071608005) box9517_2_gram3 box9517_2_gram4
private theorem box9517_2_gram2_checked : box9517_2_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_2_gram2_run box9517_2_gram2_left_eq box9517_2_gram2_right_eq box9517_2_gram3_checked box9517_2_gram4_checked

def box9517_2_gram0 : Tree 12 := .split 34 0x82b686428240824140314380213043108143403143803240431040314380431040314380431040314380431032104031438021404310b2a5ba7570834031438087b34021 5 6 (110324860391599) box9517_2_gram1 box9517_2_gram2
private theorem box9517_2_gram0_checked : box9517_2_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_2_start = true :=
  Tree.checkToFrom_split_eq box9517_2_gram0_run box9517_2_gram0_left_eq box9517_2_gram0_right_eq box9517_2_gram1_checked box9517_2_gram2_checked

def box9517_2 : CoherenceTree 12 := .box box9517_2_gram0

theorem box9517_2_checked : box9517_2.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box9517_2_gram0)
    box9517_2_start_eq box9517_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
