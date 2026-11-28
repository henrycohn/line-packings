module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18908Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18908 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18908_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18908Pattern row18908Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18908_1_start : Option (Grid 12) := box18908_1_startRows.map Grid.ofRows
private theorem box18908_1_start_eq : (some (angleStart row18908Pattern row18908Cuts (204157319045446, 204526754952379))) = box18908_1_start := by decide +kernel

private def box18908_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_1_start.bind (run row18908Orientation.signs 27 0x21532130321072a5b1a5a285a174825321538230213032102153754121303210215321303210215354a12130321074a9b1a775b32153))).map Grid.toRows)
private def box18908_1_gram0_run0 : Option (Grid 12) := box18908_1_gram0_run0Rows.map Grid.ofRows
private theorem box18908_1_gram0_run0_eq : (box18908_1_start.bind (run row18908Orientation.signs 27 0x21532130321072a5b1a5a285a174825321538230213032102153754121303210215321303210215354a12130321074a9b1a775b32153)) = box18908_1_gram0_run0 := by decide +kernel

private theorem box18908_1_gram0_run : box18908_1_start.bind (run row18908Orientation.signs 27 0x21532130321072a5b1a5a285a174825321538230213032102153754121303210215321303210215354a12130321074a9b1a775b32153) = box18908_1_gram0_run0 :=
  box18908_1_gram0_run0_eq

private def box18908_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_1_gram0_run0 0 0 2 7 (20082399958504) false).map Grid.toRows)
private def box18908_1_gram0_left : Option (Grid 12) := box18908_1_gram0_leftRows.map Grid.ofRows
private theorem box18908_1_gram0_left_eq : splitChild? row18908Orientation.signs box18908_1_gram0_run0 0 0 2 7 (20082399958504) false = box18908_1_gram0_left := by decide +kernel

private def box18908_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_1_gram0_run0 0 0 2 7 (20082399958504) true).map Grid.toRows)
private def box18908_1_gram0_right : Option (Grid 12) := box18908_1_gram0_rightRows.map Grid.ofRows
private theorem box18908_1_gram0_right_eq : splitChild? row18908Orientation.signs box18908_1_gram0_run0 0 0 2 7 (20082399958504) true = box18908_1_gram0_right := by decide +kernel

private def box18908_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_1_gram0_left.bind (run row18908Orientation.signs 3 0xb253b2715021))).map Grid.toRows)
private def box18908_1_gram1_run0 : Option (Grid 12) := box18908_1_gram1_run0Rows.map Grid.ofRows
private theorem box18908_1_gram1_run0_eq : (box18908_1_gram0_left.bind (run row18908Orientation.signs 3 0xb253b2715021)) = box18908_1_gram1_run0 := by decide +kernel

private theorem box18908_1_gram1_run : box18908_1_gram0_left.bind (run row18908Orientation.signs 3 0xb253b2715021) = box18908_1_gram1_run0 :=
  box18908_1_gram1_run0_eq

private def box18908_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_1_gram1_run0 0 0 5 11 (106167410466045) false).map Grid.toRows)
private def box18908_1_gram1_left : Option (Grid 12) := box18908_1_gram1_leftRows.map Grid.ofRows
private theorem box18908_1_gram1_left_eq : splitChild? row18908Orientation.signs box18908_1_gram1_run0 0 0 5 11 (106167410466045) false = box18908_1_gram1_left := by decide +kernel

private def box18908_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18908Orientation.signs box18908_1_gram1_run0 0 0 5 11 (106167410466045) true).map Grid.toRows)
private def box18908_1_gram1_right : Option (Grid 12) := box18908_1_gram1_rightRows.map Grid.ofRows
private theorem box18908_1_gram1_right_eq : splitChild? row18908Orientation.signs box18908_1_gram1_run0 0 0 5 11 (106167410466045) true = box18908_1_gram1_right := by decide +kernel

private def box18908_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_1_gram1_left.bind (run row18908Orientation.signs 9 0x852082baa2b8b2a88296927686b565b2b532))).map Grid.toRows)
private def box18908_1_gram2_run0 : Option (Grid 12) := box18908_1_gram2_run0Rows.map Grid.ofRows
private theorem box18908_1_gram2_run0_eq : (box18908_1_gram1_left.bind (run row18908Orientation.signs 9 0x852082baa2b8b2a88296927686b565b2b532)) = box18908_1_gram2_run0 := by decide +kernel

private theorem box18908_1_gram2_run : box18908_1_gram1_left.bind (run row18908Orientation.signs 9 0x852082baa2b8b2a88296927686b565b2b532) = box18908_1_gram2_run0 :=
  box18908_1_gram2_run0_eq

def box18908_1_gram2 : Tree 12 := .close 9 0x852082baa2b8b2a88296927686b565b2b532
private theorem box18908_1_gram2_checked : box18908_1_gram2.checkToFrom row18908Orientation.signs (fun _ => false) box18908_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box18908_1_gram2_run (by decide +kernel)

private def box18908_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_1_gram1_right.bind (run row18908Orientation.signs 5 0x82baa2b8a2b5b253b532))).map Grid.toRows)
private def box18908_1_gram3_run0 : Option (Grid 12) := box18908_1_gram3_run0Rows.map Grid.ofRows
private theorem box18908_1_gram3_run0_eq : (box18908_1_gram1_right.bind (run row18908Orientation.signs 5 0x82baa2b8a2b5b253b532)) = box18908_1_gram3_run0 := by decide +kernel

private theorem box18908_1_gram3_run : box18908_1_gram1_right.bind (run row18908Orientation.signs 5 0x82baa2b8a2b5b253b532) = box18908_1_gram3_run0 :=
  box18908_1_gram3_run0_eq

def box18908_1_gram3 : Tree 12 := .close 5 0x82baa2b8a2b5b253b532
private theorem box18908_1_gram3_checked : box18908_1_gram3.checkToFrom row18908Orientation.signs (fun _ => false) box18908_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box18908_1_gram3_run (by decide +kernel)

def box18908_1_gram1 : Tree 12 := .split 3 0xb253b2715021 5 11 (106167410466045) box18908_1_gram2 box18908_1_gram3
private theorem box18908_1_gram1_checked : box18908_1_gram1.checkToFrom row18908Orientation.signs (fun _ => false) box18908_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18908_1_gram1_run box18908_1_gram1_left_eq box18908_1_gram1_right_eq box18908_1_gram2_checked box18908_1_gram3_checked

private def box18908_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18908_1_gram0_right.bind (run row18908Orientation.signs 19 0x805282bab2a8a285a2738253a35250212130321082baa28572b3b27382537253215321303210))).map Grid.toRows)
private def box18908_1_gram4_run0 : Option (Grid 12) := box18908_1_gram4_run0Rows.map Grid.ofRows
private theorem box18908_1_gram4_run0_eq : (box18908_1_gram0_right.bind (run row18908Orientation.signs 19 0x805282bab2a8a285a2738253a35250212130321082baa28572b3b27382537253215321303210)) = box18908_1_gram4_run0 := by decide +kernel

private theorem box18908_1_gram4_run : box18908_1_gram0_right.bind (run row18908Orientation.signs 19 0x805282bab2a8a285a2738253a35250212130321082baa28572b3b27382537253215321303210) = box18908_1_gram4_run0 :=
  box18908_1_gram4_run0_eq

def box18908_1_gram4 : Tree 12 := .close 19 0x805282bab2a8a285a2738253a35250212130321082baa28572b3b27382537253215321303210
private theorem box18908_1_gram4_checked : box18908_1_gram4.checkToFrom row18908Orientation.signs (fun _ => false) box18908_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box18908_1_gram4_run (by decide +kernel)

def box18908_1_gram0 : Tree 12 := .split 27 0x21532130321072a5b1a5a285a174825321538230213032102153754121303210215321303210215354a12130321074a9b1a775b32153 2 7 (20082399958504) box18908_1_gram1 box18908_1_gram4
private theorem box18908_1_gram0_checked : box18908_1_gram0.checkToFrom row18908Orientation.signs (fun _ => false) box18908_1_start = true :=
  Tree.checkToFrom_split_eq box18908_1_gram0_run box18908_1_gram0_left_eq box18908_1_gram0_right_eq box18908_1_gram1_checked box18908_1_gram4_checked

def box18908_1 : CoherenceTree 12 := .box box18908_1_gram0

theorem box18908_1_checked : box18908_1.withAngles row18908Pattern row18908Orientation.signs row18908Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18908Pattern) (s := row18908Orientation.signs) (cuts := row18908Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18908_1_gram0)
    box18908_1_start_eq box18908_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
