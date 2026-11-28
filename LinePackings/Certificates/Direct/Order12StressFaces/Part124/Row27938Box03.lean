module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27938_3_start : Option (Grid 12) := box27938_3_startRows.map Grid.ofRows
private theorem box27938_3_start_eq : (some (angleStart row27938Pattern row27938Cuts (205635062673177, 206004498580110))) = box27938_3_start := by decide +kernel

private def box27938_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_3_start.bind (run row27938Orientation.signs 20 0x43727132703221303210923021303210213032102130321094609640213032108271946021606042))).map Grid.toRows)
private def box27938_3_gram0_run0 : Option (Grid 12) := box27938_3_gram0_run0Rows.map Grid.ofRows
private theorem box27938_3_gram0_run0_eq : (box27938_3_start.bind (run row27938Orientation.signs 20 0x43727132703221303210923021303210213032102130321094609640213032108271946021606042)) = box27938_3_gram0_run0 := by decide +kernel

private theorem box27938_3_gram0_run : box27938_3_start.bind (run row27938Orientation.signs 20 0x43727132703221303210923021303210213032102130321094609640213032108271946021606042) = box27938_3_gram0_run0 :=
  box27938_3_gram0_run0_eq

private def box27938_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_3_gram0_run0 0 0 0 7 (126275066642417) false).map Grid.toRows)
private def box27938_3_gram0_left : Option (Grid 12) := box27938_3_gram0_leftRows.map Grid.ofRows
private theorem box27938_3_gram0_left_eq : splitChild? row27938Orientation.signs box27938_3_gram0_run0 0 0 0 7 (126275066642417) false = box27938_3_gram0_left := by decide +kernel

private def box27938_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_3_gram0_run0 0 0 0 7 (126275066642417) true).map Grid.toRows)
private def box27938_3_gram0_right : Option (Grid 12) := box27938_3_gram0_rightRows.map Grid.ofRows
private theorem box27938_3_gram0_right_eq : splitChild? row27938Orientation.signs box27938_3_gram0_run0 0 0 0 7 (126275066642417) true = box27938_3_gram0_right := by decide +kernel

private def box27938_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_3_gram0_left.bind (run row27938Orientation.signs 26 0x3072704242909460924040a992a6a27690a4a281826176909460964040a990a48653a072a2818671a0416310a174716276906120))).map Grid.toRows)
private def box27938_3_gram1_run0 : Option (Grid 12) := box27938_3_gram1_run0Rows.map Grid.ofRows
private theorem box27938_3_gram1_run0_eq : (box27938_3_gram0_left.bind (run row27938Orientation.signs 26 0x3072704242909460924040a992a6a27690a4a281826176909460964040a990a48653a072a2818671a0416310a174716276906120)) = box27938_3_gram1_run0 := by decide +kernel

private theorem box27938_3_gram1_run : box27938_3_gram0_left.bind (run row27938Orientation.signs 26 0x3072704242909460924040a992a6a27690a4a281826176909460964040a990a48653a072a2818671a0416310a174716276906120) = box27938_3_gram1_run0 :=
  box27938_3_gram1_run0_eq

def box27938_3_gram1 : Tree 12 := .close 26 0x3072704242909460924040a992a6a27690a4a281826176909460964040a990a48653a072a2818671a0416310a174716276906120
private theorem box27938_3_gram1_checked : box27938_3_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box27938_3_gram1_run (by decide +kernel)

private def box27938_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_3_gram0_right.bind (run row27938Orientation.signs 5 0x92a6a281a17471606120))).map Grid.toRows)
private def box27938_3_gram2_run0 : Option (Grid 12) := box27938_3_gram2_run0Rows.map Grid.ofRows
private theorem box27938_3_gram2_run0_eq : (box27938_3_gram0_right.bind (run row27938Orientation.signs 5 0x92a6a281a17471606120)) = box27938_3_gram2_run0 := by decide +kernel

private theorem box27938_3_gram2_run : box27938_3_gram0_right.bind (run row27938Orientation.signs 5 0x92a6a281a17471606120) = box27938_3_gram2_run0 :=
  box27938_3_gram2_run0_eq

private def box27938_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_3_gram2_run0 0 0 1 7 (-66510494607934) false).map Grid.toRows)
private def box27938_3_gram2_left : Option (Grid 12) := box27938_3_gram2_leftRows.map Grid.ofRows
private theorem box27938_3_gram2_left_eq : splitChild? row27938Orientation.signs box27938_3_gram2_run0 0 0 1 7 (-66510494607934) false = box27938_3_gram2_left := by decide +kernel

private def box27938_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_3_gram2_run0 0 0 1 7 (-66510494607934) true).map Grid.toRows)
private def box27938_3_gram2_right : Option (Grid 12) := box27938_3_gram2_rightRows.map Grid.ofRows
private theorem box27938_3_gram2_right_eq : splitChild? row27938Orientation.signs box27938_3_gram2_run0 0 0 1 7 (-66510494607934) true = box27938_3_gram2_right := by decide +kernel

private def box27938_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_3_gram2_left.bind (run row27938Orientation.signs 15 0x32a1a3414321219091a792a691a671a4a284a17490728471827170317321))).map Grid.toRows)
private def box27938_3_gram3_run0 : Option (Grid 12) := box27938_3_gram3_run0Rows.map Grid.ofRows
private theorem box27938_3_gram3_run0_eq : (box27938_3_gram2_left.bind (run row27938Orientation.signs 15 0x32a1a3414321219091a792a691a671a4a284a17490728471827170317321)) = box27938_3_gram3_run0 := by decide +kernel

private theorem box27938_3_gram3_run : box27938_3_gram2_left.bind (run row27938Orientation.signs 15 0x32a1a3414321219091a792a691a671a4a284a17490728471827170317321) = box27938_3_gram3_run0 :=
  box27938_3_gram3_run0_eq

def box27938_3_gram3 : Tree 12 := .close 15 0x32a1a3414321219091a792a691a671a4a284a17490728471827170317321
private theorem box27938_3_gram3_checked : box27938_3_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27938_3_gram3_run (by decide +kernel)

private def box27938_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_3_gram2_right.bind (run row27938Orientation.signs 6 0x42909240907292a6a281a174))).map Grid.toRows)
private def box27938_3_gram4_run0 : Option (Grid 12) := box27938_3_gram4_run0Rows.map Grid.ofRows
private theorem box27938_3_gram4_run0_eq : (box27938_3_gram2_right.bind (run row27938Orientation.signs 6 0x42909240907292a6a281a174)) = box27938_3_gram4_run0 := by decide +kernel

private theorem box27938_3_gram4_run : box27938_3_gram2_right.bind (run row27938Orientation.signs 6 0x42909240907292a6a281a174) = box27938_3_gram4_run0 :=
  box27938_3_gram4_run0_eq

def box27938_3_gram4 : Tree 12 := .close 6 0x42909240907292a6a281a174
private theorem box27938_3_gram4_checked : box27938_3_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27938_3_gram4_run (by decide +kernel)

def box27938_3_gram2 : Tree 12 := .split 5 0x92a6a281a17471606120 1 7 (-66510494607934) box27938_3_gram3 box27938_3_gram4
private theorem box27938_3_gram2_checked : box27938_3_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_3_gram2_run box27938_3_gram2_left_eq box27938_3_gram2_right_eq box27938_3_gram3_checked box27938_3_gram4_checked

def box27938_3_gram0 : Tree 12 := .split 20 0x43727132703221303210923021303210213032102130321094609640213032108271946021606042 0 7 (126275066642417) box27938_3_gram1 box27938_3_gram2
private theorem box27938_3_gram0_checked : box27938_3_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_3_start = true :=
  Tree.checkToFrom_split_eq box27938_3_gram0_run box27938_3_gram0_left_eq box27938_3_gram0_right_eq box27938_3_gram1_checked box27938_3_gram2_checked

def box27938_3 : CoherenceTree 12 := .box box27938_3_gram0

theorem box27938_3_checked : box27938_3.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27938_3_gram0)
    box27938_3_start_eq box27938_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
