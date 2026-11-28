module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23881_6_start : Option (Grid 12) := box23881_6_startRows.map Grid.ofRows
private theorem box23881_6_start_eq : (some (angleStart row23881Pattern row23881Cuts (206004498580110, 206373934487043))) = box23881_6_start := by decide +kernel

private def box23881_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_6_start.bind (run row23881Orientation.signs 14 0x21303210216060525021213032102130321021303210216021303210))).map Grid.toRows)
private def box23881_6_gram0_run0 : Option (Grid 12) := box23881_6_gram0_run0Rows.map Grid.ofRows
private theorem box23881_6_gram0_run0_eq : (box23881_6_start.bind (run row23881Orientation.signs 14 0x21303210216060525021213032102130321021303210216021303210)) = box23881_6_gram0_run0 := by decide +kernel

private theorem box23881_6_gram0_run : box23881_6_start.bind (run row23881Orientation.signs 14 0x21303210216060525021213032102130321021303210216021303210) = box23881_6_gram0_run0 :=
  box23881_6_gram0_run0_eq

private def box23881_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_6_gram0_run0 0 0 1 11 (129525590104546) false).map Grid.toRows)
private def box23881_6_gram0_left : Option (Grid 12) := box23881_6_gram0_leftRows.map Grid.ofRows
private theorem box23881_6_gram0_left_eq : splitChild? row23881Orientation.signs box23881_6_gram0_run0 0 0 1 11 (129525590104546) false = box23881_6_gram0_left := by decide +kernel

private def box23881_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_6_gram0_run0 0 0 1 11 (129525590104546) true).map Grid.toRows)
private def box23881_6_gram0_right : Option (Grid 12) := box23881_6_gram0_rightRows.map Grid.ofRows
private theorem box23881_6_gram0_right_eq : splitChild? row23881Orientation.signs box23881_6_gram0_run0 0 0 1 11 (129525590104546) true = box23881_6_gram0_right := by decide +kernel

private def box23881_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_6_gram0_left.bind (run row23881Orientation.signs 26 0x3296639592659563926392539562635232519231916021303210539691532153635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_6_gram1_run0 : Option (Grid 12) := box23881_6_gram1_run0Rows.map Grid.ofRows
private theorem box23881_6_gram1_run0_eq : (box23881_6_gram0_left.bind (run row23881Orientation.signs 26 0x3296639592659563926392539562635232519231916021303210539691532153635221303210539663522130321021b521303210)) = box23881_6_gram1_run0 := by decide +kernel

private theorem box23881_6_gram1_run : box23881_6_gram0_left.bind (run row23881Orientation.signs 26 0x3296639592659563926392539562635232519231916021303210539691532153635221303210539663522130321021b521303210) = box23881_6_gram1_run0 :=
  box23881_6_gram1_run0_eq

def box23881_6_gram1 : Tree 12 := .close 26 0x3296639592659563926392539562635232519231916021303210539691532153635221303210539663522130321021b521303210
private theorem box23881_6_gram1_checked : box23881_6_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_6_gram1_run (by decide +kernel)

private theorem box23881_6_gram2_run : box23881_6_gram0_right.bind (run row23881Orientation.signs 0 0x0) = box23881_6_gram0_right :=
  run_from_zero row23881Orientation.signs 0 box23881_6_gram0_right

private def box23881_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_6_gram0_right 0 0 0 5 (166217044666814) false).map Grid.toRows)
private def box23881_6_gram2_left : Option (Grid 12) := box23881_6_gram2_leftRows.map Grid.ofRows
private theorem box23881_6_gram2_left_eq : splitChild? row23881Orientation.signs box23881_6_gram0_right 0 0 0 5 (166217044666814) false = box23881_6_gram2_left := by decide +kernel

private def box23881_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_6_gram0_right 0 0 0 5 (166217044666814) true).map Grid.toRows)
private def box23881_6_gram2_right : Option (Grid 12) := box23881_6_gram2_rightRows.map Grid.ofRows
private theorem box23881_6_gram2_right_eq : splitChild? row23881Orientation.signs box23881_6_gram0_right 0 0 0 5 (166217044666814) true = box23881_6_gram2_right := by decide +kernel

private def box23881_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_6_gram2_left.bind (run row23881Orientation.signs 12 0x325121303210539621602130631032106152605250212150))).map Grid.toRows)
private def box23881_6_gram3_run0 : Option (Grid 12) := box23881_6_gram3_run0Rows.map Grid.ofRows
private theorem box23881_6_gram3_run0_eq : (box23881_6_gram2_left.bind (run row23881Orientation.signs 12 0x325121303210539621602130631032106152605250212150)) = box23881_6_gram3_run0 := by decide +kernel

private theorem box23881_6_gram3_run : box23881_6_gram2_left.bind (run row23881Orientation.signs 12 0x325121303210539621602130631032106152605250212150) = box23881_6_gram3_run0 :=
  box23881_6_gram3_run0_eq

def box23881_6_gram3 : Tree 12 := .close 12 0x325121303210539621602130631032106152605250212150
private theorem box23881_6_gram3_checked : box23881_6_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_6_gram3_run (by decide +kernel)

private def box23881_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_6_gram2_right.bind (run row23881Orientation.signs 32 0x52969253956053103210539621539562635260529231503191602160213053103210539692659563215363526052503132105396215363522130531032105396635250312130321053962160631060525310))).map Grid.toRows)
private def box23881_6_gram4_run0 : Option (Grid 12) := box23881_6_gram4_run0Rows.map Grid.ofRows
private theorem box23881_6_gram4_run0_eq : (box23881_6_gram2_right.bind (run row23881Orientation.signs 32 0x52969253956053103210539621539562635260529231503191602160213053103210539692659563215363526052503132105396215363522130531032105396635250312130321053962160631060525310)) = box23881_6_gram4_run0 := by decide +kernel

private def box23881_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_6_gram4_run0.bind (run row23881Orientation.signs 9 0x529692539560531032105396215395626352))).map Grid.toRows)
private def box23881_6_gram4_run32 : Option (Grid 12) := box23881_6_gram4_run32Rows.map Grid.ofRows
private theorem box23881_6_gram4_run32_eq : (box23881_6_gram4_run0.bind (run row23881Orientation.signs 9 0x529692539560531032105396215395626352)) = box23881_6_gram4_run32 := by decide +kernel

private theorem box23881_6_gram4_run : box23881_6_gram2_right.bind (run row23881Orientation.signs 41 0x52969253956053103210539621539562635260529231503191602160213053103210539692659563215363526052503132105396215363522130531032105396635250312130321053962160631060525310) = box23881_6_gram4_run32 :=
  run_from_eq row23881Orientation.signs 32 9 0x52969253956053103210539621539562635260529231503191602160213053103210539692659563215363526052503132105396215363522130531032105396635250312130321053962160631060525310 box23881_6_gram4_run0_eq (box23881_6_gram4_run32_eq)

def box23881_6_gram4 : Tree 12 := .close 41 0x52969253956053103210539621539562635260529231503191602160213053103210539692659563215363526052503132105396215363522130531032105396635250312130321053962160631060525310
private theorem box23881_6_gram4_checked : box23881_6_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box23881_6_gram4_run (by decide +kernel)

def box23881_6_gram2 : Tree 12 := .split 0 0x0 0 5 (166217044666814) box23881_6_gram3 box23881_6_gram4
private theorem box23881_6_gram2_checked : box23881_6_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_6_gram2_run box23881_6_gram2_left_eq box23881_6_gram2_right_eq box23881_6_gram3_checked box23881_6_gram4_checked

def box23881_6_gram0 : Tree 12 := .split 14 0x21303210216060525021213032102130321021303210216021303210 1 11 (129525590104546) box23881_6_gram1 box23881_6_gram2
private theorem box23881_6_gram0_checked : box23881_6_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_6_start = true :=
  Tree.checkToFrom_split_eq box23881_6_gram0_run box23881_6_gram0_left_eq box23881_6_gram0_right_eq box23881_6_gram1_checked box23881_6_gram2_checked

def box23881_6 : CoherenceTree 12 := .box box23881_6_gram0

theorem box23881_6_checked : box23881_6.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23881_6_gram0)
    box23881_6_start_eq box23881_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
