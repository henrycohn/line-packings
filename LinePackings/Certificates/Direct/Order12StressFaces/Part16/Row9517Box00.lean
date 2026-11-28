module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box9517_0_start : Option (Grid 12) := box9517_0_startRows.map Grid.ofRows
private theorem box9517_0_start_eq : (some (angleStart row9517Pattern row9517Cuts (203787883138514, 204157319045446))) = box9517_0_start := by decide +kernel

private def box9517_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_0_start.bind (run row9517Orientation.signs 27 0x82b68642403143808240824140312130431081434031438032404310b2a5403143804310ba7540314380431032104031438021404021))).map Grid.toRows)
private def box9517_0_gram0_run0 : Option (Grid 12) := box9517_0_gram0_run0Rows.map Grid.ofRows
private theorem box9517_0_gram0_run0_eq : (box9517_0_start.bind (run row9517Orientation.signs 27 0x82b68642403143808240824140312130431081434031438032404310b2a5403143804310ba7540314380431032104031438021404021)) = box9517_0_gram0_run0 := by decide +kernel

private theorem box9517_0_gram0_run : box9517_0_start.bind (run row9517Orientation.signs 27 0x82b68642403143808240824140312130431081434031438032404310b2a5403143804310ba7540314380431032104031438021404021) = box9517_0_gram0_run0 :=
  box9517_0_gram0_run0_eq

private def box9517_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_0_gram0_run0 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box9517_0_gram0_left : Option (Grid 12) := box9517_0_gram0_leftRows.map Grid.ofRows
private theorem box9517_0_gram0_left_eq : splitChild? row9517Orientation.signs box9517_0_gram0_run0 0 0 5 6 (108883598559678) false = box9517_0_gram0_left := by decide +kernel

private def box9517_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_0_gram0_run0 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box9517_0_gram0_right : Option (Grid 12) := box9517_0_gram0_rightRows.map Grid.ofRows
private theorem box9517_0_gram0_right_eq : splitChild? row9517Orientation.signs box9517_0_gram0_run0 0 0 5 6 (108883598559678) true = box9517_0_gram0_right := by decide +kernel

private def box9517_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_0_gram0_left.bind (run row9517Orientation.signs 13 0x428082b686424280824082b64295864292b882b6b26586428240))).map Grid.toRows)
private def box9517_0_gram1_run0 : Option (Grid 12) := box9517_0_gram1_run0Rows.map Grid.ofRows
private theorem box9517_0_gram1_run0_eq : (box9517_0_gram0_left.bind (run row9517Orientation.signs 13 0x428082b686424280824082b64295864292b882b6b26586428240)) = box9517_0_gram1_run0 := by decide +kernel

private theorem box9517_0_gram1_run : box9517_0_gram0_left.bind (run row9517Orientation.signs 13 0x428082b686424280824082b64295864292b882b6b26586428240) = box9517_0_gram1_run0 :=
  box9517_0_gram1_run0_eq

def box9517_0_gram1 : Tree 12 := .close 13 0x428082b686424280824082b64295864292b882b6b26586428240
private theorem box9517_0_gram1_checked : box9517_0_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box9517_0_gram1_run (by decide +kernel)

private def box9517_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_0_gram0_right.bind (run row9517Orientation.signs 12 0x324082b6b2a5ba756084506286426342756196b560845164))).map Grid.toRows)
private def box9517_0_gram2_run0 : Option (Grid 12) := box9517_0_gram2_run0Rows.map Grid.ofRows
private theorem box9517_0_gram2_run0_eq : (box9517_0_gram0_right.bind (run row9517Orientation.signs 12 0x324082b6b2a5ba756084506286426342756196b560845164)) = box9517_0_gram2_run0 := by decide +kernel

private theorem box9517_0_gram2_run : box9517_0_gram0_right.bind (run row9517Orientation.signs 12 0x324082b6b2a5ba756084506286426342756196b560845164) = box9517_0_gram2_run0 :=
  box9517_0_gram2_run0_eq

private def box9517_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_0_gram2_run0 0 0 6 9 (-84656324290587) false).map Grid.toRows)
private def box9517_0_gram2_left : Option (Grid 12) := box9517_0_gram2_leftRows.map Grid.ofRows
private theorem box9517_0_gram2_left_eq : splitChild? row9517Orientation.signs box9517_0_gram2_run0 0 0 6 9 (-84656324290587) false = box9517_0_gram2_left := by decide +kernel

private def box9517_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_0_gram2_run0 0 0 6 9 (-84656324290587) true).map Grid.toRows)
private def box9517_0_gram2_right : Option (Grid 12) := box9517_0_gram2_rightRows.map Grid.ofRows
private theorem box9517_0_gram2_right_eq : splitChild? row9517Orientation.signs box9517_0_gram2_run0 0 0 6 9 (-84656324290587) true = box9517_0_gram2_right := by decide +kernel

private def box9517_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_0_gram2_left.bind (run row9517Orientation.signs 16 0x82b5b265856286528540824065a985b682b65463506286424031432121305320))).map Grid.toRows)
private def box9517_0_gram3_run0 : Option (Grid 12) := box9517_0_gram3_run0Rows.map Grid.ofRows
private theorem box9517_0_gram3_run0_eq : (box9517_0_gram2_left.bind (run row9517Orientation.signs 16 0x82b5b265856286528540824065a985b682b65463506286424031432121305320)) = box9517_0_gram3_run0 := by decide +kernel

private theorem box9517_0_gram3_run : box9517_0_gram2_left.bind (run row9517Orientation.signs 16 0x82b5b265856286528540824065a985b682b65463506286424031432121305320) = box9517_0_gram3_run0 :=
  box9517_0_gram3_run0_eq

def box9517_0_gram3 : Tree 12 := .close 16 0x82b5b265856286528540824065a985b682b65463506286424031432121305320
private theorem box9517_0_gram3_checked : box9517_0_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_0_gram3_run (by decide +kernel)

private def box9517_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_0_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694))).map Grid.toRows)
private def box9517_0_gram4_run0 : Option (Grid 12) := box9517_0_gram4_run0Rows.map Grid.ofRows
private theorem box9517_0_gram4_run0_eq : (box9517_0_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694)) = box9517_0_gram4_run0 := by decide +kernel

private theorem box9517_0_gram4_run : box9517_0_gram2_right.bind (run row9517Orientation.signs 5 0x865286b985b682b68694) = box9517_0_gram4_run0 :=
  box9517_0_gram4_run0_eq

def box9517_0_gram4 : Tree 12 := .close 5 0x865286b985b682b68694
private theorem box9517_0_gram4_checked : box9517_0_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_0_gram4_run (by decide +kernel)

def box9517_0_gram2 : Tree 12 := .split 12 0x324082b6b2a5ba756084506286426342756196b560845164 6 9 (-84656324290587) box9517_0_gram3 box9517_0_gram4
private theorem box9517_0_gram2_checked : box9517_0_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box9517_0_gram2_run box9517_0_gram2_left_eq box9517_0_gram2_right_eq box9517_0_gram3_checked box9517_0_gram4_checked

def box9517_0_gram0 : Tree 12 := .split 27 0x82b68642403143808240824140312130431081434031438032404310b2a5403143804310ba7540314380431032104031438021404021 5 6 (108883598559678) box9517_0_gram1 box9517_0_gram2
private theorem box9517_0_gram0_checked : box9517_0_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_0_start = true :=
  Tree.checkToFrom_split_eq box9517_0_gram0_run box9517_0_gram0_left_eq box9517_0_gram0_right_eq box9517_0_gram1_checked box9517_0_gram2_checked

def box9517_0 : CoherenceTree 12 := .box box9517_0_gram0

theorem box9517_0_checked : box9517_0.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box9517_0_gram0)
    box9517_0_start_eq box9517_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
