module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12286_0_start : Option (Grid 12) := box12286_0_startRows.map Grid.ofRows
private theorem box12286_0_start_eq : (some (angleStart row12286Pattern row12286Cuts (203787883138514, 204157319045446))) = box12286_0_start := by decide +kernel

private def box12286_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_0_start.bind (run row12286Orientation.signs 32 0x64a88461a82161838163618281322130321032862130632032103286613021306320321032862130632032103286213063203210328621306320321021303210213032102130321032606082a852))).map Grid.toRows)
private def box12286_0_gram0_run0 : Option (Grid 12) := box12286_0_gram0_run0Rows.map Grid.ofRows
private theorem box12286_0_gram0_run0_eq : (box12286_0_start.bind (run row12286Orientation.signs 32 0x64a88461a82161838163618281322130321032862130632032103286613021306320321032862130632032103286213063203210328621306320321021303210213032102130321032606082a852)) = box12286_0_gram0_run0 := by decide +kernel

private def box12286_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_0_gram0_run0.bind (run row12286Orientation.signs 7 0x64a88461a8216183816361828132))).map Grid.toRows)
private def box12286_0_gram0_run32 : Option (Grid 12) := box12286_0_gram0_run32Rows.map Grid.ofRows
private theorem box12286_0_gram0_run32_eq : (box12286_0_gram0_run0.bind (run row12286Orientation.signs 7 0x64a88461a8216183816361828132)) = box12286_0_gram0_run32 := by decide +kernel

private theorem box12286_0_gram0_run : box12286_0_start.bind (run row12286Orientation.signs 39 0x64a88461a82161838163618281322130321032862130632032103286613021306320321032862130632032103286213063203210328621306320321021303210213032102130321032606082a852) = box12286_0_gram0_run32 :=
  run_from_eq row12286Orientation.signs 32 7 0x64a88461a82161838163618281322130321032862130632032103286613021306320321032862130632032103286213063203210328621306320321021303210213032102130321032606082a852 box12286_0_gram0_run0_eq (box12286_0_gram0_run32_eq)

private def box12286_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_0_gram0_run32 0 0 6 11 (-108883598559678) false).map Grid.toRows)
private def box12286_0_gram0_left : Option (Grid 12) := box12286_0_gram0_leftRows.map Grid.ofRows
private theorem box12286_0_gram0_left_eq : splitChild? row12286Orientation.signs box12286_0_gram0_run32 0 0 6 11 (-108883598559678) false = box12286_0_gram0_left := by decide +kernel

private def box12286_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_0_gram0_run32 0 0 6 11 (-108883598559678) true).map Grid.toRows)
private def box12286_0_gram0_right : Option (Grid 12) := box12286_0_gram0_rightRows.map Grid.ofRows
private theorem box12286_0_gram0_right_eq : splitChild? row12286Orientation.signs box12286_0_gram0_run32 0 0 6 11 (-108883598559678) true = box12286_0_gram0_right := by decide +kernel

private def box12286_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_0_gram0_left.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841))).map Grid.toRows)
private def box12286_0_gram1_run0 : Option (Grid 12) := box12286_0_gram1_run0Rows.map Grid.ofRows
private theorem box12286_0_gram1_run0_eq : (box12286_0_gram0_left.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841)) = box12286_0_gram1_run0 := by decide +kernel

private theorem box12286_0_gram1_run : box12286_0_gram0_left.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841) = box12286_0_gram1_run0 :=
  box12286_0_gram1_run0_eq

def box12286_0_gram1 : Tree 12 := .close 5 0x3210218661a4a182a841
private theorem box12286_0_gram1_checked : box12286_0_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12286_0_gram1_run (by decide +kernel)

private def box12286_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_0_gram0_right.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841))).map Grid.toRows)
private def box12286_0_gram2_run0 : Option (Grid 12) := box12286_0_gram2_run0Rows.map Grid.ofRows
private theorem box12286_0_gram2_run0_eq : (box12286_0_gram0_right.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841)) = box12286_0_gram2_run0 := by decide +kernel

private theorem box12286_0_gram2_run : box12286_0_gram0_right.bind (run row12286Orientation.signs 5 0x3210218661a4a182a841) = box12286_0_gram2_run0 :=
  box12286_0_gram2_run0_eq

def box12286_0_gram2 : Tree 12 := .close 5 0x3210218661a4a182a841
private theorem box12286_0_gram2_checked : box12286_0_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box12286_0_gram2_run (by decide +kernel)

def box12286_0_gram0 : Tree 12 := .split 39 0x64a88461a82161838163618281322130321032862130632032103286613021306320321032862130632032103286213063203210328621306320321021303210213032102130321032606082a852 6 11 (-108883598559678) box12286_0_gram1 box12286_0_gram2
private theorem box12286_0_gram0_checked : box12286_0_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_0_start = true :=
  Tree.checkToFrom_split_eq box12286_0_gram0_run box12286_0_gram0_left_eq box12286_0_gram0_right_eq box12286_0_gram1_checked box12286_0_gram2_checked

def box12286_0 : CoherenceTree 12 := .box box12286_0_gram0

theorem box12286_0_checked : box12286_0.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12286_0_gram0)
    box12286_0_start_eq box12286_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
