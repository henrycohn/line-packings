module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box25292_1_start : Option (Grid 12) := box25292_1_startRows.map Grid.ofRows
private theorem box25292_1_start_eq : (some (angleStart row25292Pattern row25292Cuts (204157319045446, 204526754952379))) = box25292_1_start := by decide +kernel

private def box25292_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_1_start.bind (run row25292Orientation.signs 30 0x8261617498647483807387617621218061748261762121809640617460749264826176214280218082612180826121303210a1859053904332712160))).map Grid.toRows)
private def box25292_1_gram0_run0 : Option (Grid 12) := box25292_1_gram0_run0Rows.map Grid.ofRows
private theorem box25292_1_gram0_run0_eq : (box25292_1_start.bind (run row25292Orientation.signs 30 0x8261617498647483807387617621218061748261762121809640617460749264826176214280218082612180826121303210a1859053904332712160)) = box25292_1_gram0_run0 := by decide +kernel

private theorem box25292_1_gram0_run : box25292_1_start.bind (run row25292Orientation.signs 30 0x8261617498647483807387617621218061748261762121809640617460749264826176214280218082612180826121303210a1859053904332712160) = box25292_1_gram0_run0 :=
  box25292_1_gram0_run0_eq

private def box25292_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_1_gram0_run0 0 0 0 9 (-63033255222303) false).map Grid.toRows)
private def box25292_1_gram0_left : Option (Grid 12) := box25292_1_gram0_leftRows.map Grid.ofRows
private theorem box25292_1_gram0_left_eq : splitChild? row25292Orientation.signs box25292_1_gram0_run0 0 0 0 9 (-63033255222303) false = box25292_1_gram0_left := by decide +kernel

private def box25292_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_1_gram0_run0 0 0 0 9 (-63033255222303) true).map Grid.toRows)
private def box25292_1_gram0_right : Option (Grid 12) := box25292_1_gram0_rightRows.map Grid.ofRows
private theorem box25292_1_gram0_right_eq : splitChild? row25292Orientation.signs box25292_1_gram0_run0 0 0 0 9 (-63033255222303) true = box25292_1_gram0_right := by decide +kernel

private def box25292_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_1_gram0_left.bind (run row25292Orientation.signs 26 0x90629642604242313290928021809840964093409820321042766074748380739082928198618261872176212180984096409140))).map Grid.toRows)
private def box25292_1_gram1_run0 : Option (Grid 12) := box25292_1_gram1_run0Rows.map Grid.ofRows
private theorem box25292_1_gram1_run0_eq : (box25292_1_gram0_left.bind (run row25292Orientation.signs 26 0x90629642604242313290928021809840964093409820321042766074748380739082928198618261872176212180984096409140)) = box25292_1_gram1_run0 := by decide +kernel

private theorem box25292_1_gram1_run : box25292_1_gram0_left.bind (run row25292Orientation.signs 26 0x90629642604242313290928021809840964093409820321042766074748380739082928198618261872176212180984096409140) = box25292_1_gram1_run0 :=
  box25292_1_gram1_run0_eq

def box25292_1_gram1 : Tree 12 := .close 26 0x90629642604242313290928021809840964093409820321042766074748380739082928198618261872176212180984096409140
private theorem box25292_1_gram1_checked : box25292_1_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box25292_1_gram1_run (by decide +kernel)

private def box25292_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_1_gram0_right.bind (run row25292Orientation.signs 10 0x8261617474838073a08190418721762121809130))).map Grid.toRows)
private def box25292_1_gram2_run0 : Option (Grid 12) := box25292_1_gram2_run0Rows.map Grid.ofRows
private theorem box25292_1_gram2_run0_eq : (box25292_1_gram0_right.bind (run row25292Orientation.signs 10 0x8261617474838073a08190418721762121809130)) = box25292_1_gram2_run0 := by decide +kernel

private theorem box25292_1_gram2_run : box25292_1_gram0_right.bind (run row25292Orientation.signs 10 0x8261617474838073a08190418721762121809130) = box25292_1_gram2_run0 :=
  box25292_1_gram2_run0_eq

private def box25292_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_1_gram2_run0 0 0 0 9 (-20312490645721) false).map Grid.toRows)
private def box25292_1_gram2_left : Option (Grid 12) := box25292_1_gram2_leftRows.map Grid.ofRows
private theorem box25292_1_gram2_left_eq : splitChild? row25292Orientation.signs box25292_1_gram2_run0 0 0 0 9 (-20312490645721) false = box25292_1_gram2_left := by decide +kernel

private def box25292_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_1_gram2_run0 0 0 0 9 (-20312490645721) true).map Grid.toRows)
private def box25292_1_gram2_right : Option (Grid 12) := box25292_1_gram2_rightRows.map Grid.ofRows
private theorem box25292_1_gram2_right_eq : splitChild? row25292Orientation.signs box25292_1_gram2_run0 0 0 0 9 (-20312490645721) true = box25292_1_gram2_right := by decide +kernel

private def box25292_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_1_gram2_left.bind (run row25292Orientation.signs 32 0xa281a271a761a195a980a681a081a185a261852152939280521032108073327187618261a0515041218061747483807354918261872176212180984093409140))).map Grid.toRows)
private def box25292_1_gram3_run0 : Option (Grid 12) := box25292_1_gram3_run0Rows.map Grid.ofRows
private theorem box25292_1_gram3_run0_eq : (box25292_1_gram2_left.bind (run row25292Orientation.signs 32 0xa281a271a761a195a980a681a081a185a261852152939280521032108073327187618261a0515041218061747483807354918261872176212180984093409140)) = box25292_1_gram3_run0 := by decide +kernel

private theorem box25292_1_gram3_run : box25292_1_gram2_left.bind (run row25292Orientation.signs 32 0xa281a271a761a195a980a681a081a185a261852152939280521032108073327187618261a0515041218061747483807354918261872176212180984093409140) = box25292_1_gram3_run0 :=
  box25292_1_gram3_run0_eq

def box25292_1_gram3 : Tree 12 := .close 32 0xa281a271a761a195a980a681a081a185a261852152939280521032108073327187618261a0515041218061747483807354918261872176212180984093409140
private theorem box25292_1_gram3_checked : box25292_1_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box25292_1_gram3_run (by decide +kernel)

private def box25292_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_1_gram2_right.bind (run row25292Orientation.signs 13 0xa051a1766174a681a081a19550937621a9802180984093409140))).map Grid.toRows)
private def box25292_1_gram4_run0 : Option (Grid 12) := box25292_1_gram4_run0Rows.map Grid.ofRows
private theorem box25292_1_gram4_run0_eq : (box25292_1_gram2_right.bind (run row25292Orientation.signs 13 0xa051a1766174a681a081a19550937621a9802180984093409140)) = box25292_1_gram4_run0 := by decide +kernel

private theorem box25292_1_gram4_run : box25292_1_gram2_right.bind (run row25292Orientation.signs 13 0xa051a1766174a681a081a19550937621a9802180984093409140) = box25292_1_gram4_run0 :=
  box25292_1_gram4_run0_eq

def box25292_1_gram4 : Tree 12 := .close 13 0xa051a1766174a681a081a19550937621a9802180984093409140
private theorem box25292_1_gram4_checked : box25292_1_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box25292_1_gram4_run (by decide +kernel)

def box25292_1_gram2 : Tree 12 := .split 10 0x8261617474838073a08190418721762121809130 0 9 (-20312490645721) box25292_1_gram3 box25292_1_gram4
private theorem box25292_1_gram2_checked : box25292_1_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_1_gram2_run box25292_1_gram2_left_eq box25292_1_gram2_right_eq box25292_1_gram3_checked box25292_1_gram4_checked

def box25292_1_gram0 : Tree 12 := .split 30 0x8261617498647483807387617621218061748261762121809640617460749264826176214280218082612180826121303210a1859053904332712160 0 9 (-63033255222303) box25292_1_gram1 box25292_1_gram2
private theorem box25292_1_gram0_checked : box25292_1_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_1_start = true :=
  Tree.checkToFrom_split_eq box25292_1_gram0_run box25292_1_gram0_left_eq box25292_1_gram0_right_eq box25292_1_gram1_checked box25292_1_gram2_checked

def box25292_1 : CoherenceTree 12 := .box box25292_1_gram0

theorem box25292_1_checked : box25292_1.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box25292_1_gram0)
    box25292_1_start_eq box25292_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
