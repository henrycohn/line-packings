module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box27938_1_start : Option (Grid 12) := box27938_1_startRows.map Grid.ofRows
private theorem box27938_1_start_eq : (some (angleStart row27938Pattern row27938Cuts (204526754952379, 205265626766245))) = box27938_1_start := by decide +kernel

private def box27938_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_1_start.bind (run row27938Orientation.signs 20 0x92a67032a281923021303210a1747132946096402130321094602130321021303210827121606042))).map Grid.toRows)
private def box27938_1_gram0_run0 : Option (Grid 12) := box27938_1_gram0_run0Rows.map Grid.ofRows
private theorem box27938_1_gram0_run0_eq : (box27938_1_start.bind (run row27938Orientation.signs 20 0x92a67032a281923021303210a1747132946096402130321094602130321021303210827121606042)) = box27938_1_gram0_run0 := by decide +kernel

private theorem box27938_1_gram0_run : box27938_1_start.bind (run row27938Orientation.signs 20 0x92a67032a281923021303210a1747132946096402130321094602130321021303210827121606042) = box27938_1_gram0_run0 :=
  box27938_1_gram0_run0_eq

private def box27938_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_1_gram0_run0 0 0 0 7 (123143058768270) false).map Grid.toRows)
private def box27938_1_gram0_left : Option (Grid 12) := box27938_1_gram0_leftRows.map Grid.ofRows
private theorem box27938_1_gram0_left_eq : splitChild? row27938Orientation.signs box27938_1_gram0_run0 0 0 0 7 (123143058768270) false = box27938_1_gram0_left := by decide +kernel

private def box27938_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_1_gram0_run0 0 0 0 7 (123143058768270) true).map Grid.toRows)
private def box27938_1_gram0_right : Option (Grid 12) := box27938_1_gram0_rightRows.map Grid.ofRows
private theorem box27938_1_gram0_right_eq : splitChild? row27938Orientation.signs box27938_1_gram0_run0 0 0 0 7 (123143058768270) true = box27938_1_gram0_right := by decide +kernel

private def box27938_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_1_gram0_left.bind (run row27938Orientation.signs 10 0x40a990a4a072a281a041a276a174716276906120))).map Grid.toRows)
private def box27938_1_gram1_run0 : Option (Grid 12) := box27938_1_gram1_run0Rows.map Grid.ofRows
private theorem box27938_1_gram1_run0_eq : (box27938_1_gram0_left.bind (run row27938Orientation.signs 10 0x40a990a4a072a281a041a276a174716276906120)) = box27938_1_gram1_run0 := by decide +kernel

private theorem box27938_1_gram1_run : box27938_1_gram0_left.bind (run row27938Orientation.signs 10 0x40a990a4a072a281a041a276a174716276906120) = box27938_1_gram1_run0 :=
  box27938_1_gram1_run0_eq

def box27938_1_gram1 : Tree 12 := .close 10 0x40a990a4a072a281a041a276a174716276906120
private theorem box27938_1_gram1_checked : box27938_1_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27938_1_gram1_run (by decide +kernel)

private def box27938_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_1_gram0_right.bind (run row27938Orientation.signs 4 0x1074709292409072))).map Grid.toRows)
private def box27938_1_gram2_run0 : Option (Grid 12) := box27938_1_gram2_run0Rows.map Grid.ofRows
private theorem box27938_1_gram2_run0_eq : (box27938_1_gram0_right.bind (run row27938Orientation.signs 4 0x1074709292409072)) = box27938_1_gram2_run0 := by decide +kernel

private theorem box27938_1_gram2_run : box27938_1_gram0_right.bind (run row27938Orientation.signs 4 0x1074709292409072) = box27938_1_gram2_run0 :=
  box27938_1_gram2_run0_eq

def box27938_1_gram2 : Tree 12 := .close 4 0x1074709292409072
private theorem box27938_1_gram2_checked : box27938_1_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27938_1_gram2_run (by decide +kernel)

def box27938_1_gram0 : Tree 12 := .split 20 0x92a67032a281923021303210a1747132946096402130321094602130321021303210827121606042 0 7 (123143058768270) box27938_1_gram1 box27938_1_gram2
private theorem box27938_1_gram0_checked : box27938_1_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_1_start = true :=
  Tree.checkToFrom_split_eq box27938_1_gram0_run box27938_1_gram0_left_eq box27938_1_gram0_right_eq box27938_1_gram1_checked box27938_1_gram2_checked

def box27938_1 : CoherenceTree 12 := .box box27938_1_gram0

theorem box27938_1_checked : box27938_1.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box27938_1_gram0)
    box27938_1_start_eq box27938_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
