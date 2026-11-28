module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27810_0_start : Option (Grid 12) := box27810_0_startRows.map Grid.ofRows
private theorem box27810_0_start_eq : (some (angleStart row27810Pattern row27810Cuts (203787883138514, 205265626766245))) = box27810_0_start := by decide +kernel

private def box27810_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_0_start.bind (run row27810Orientation.signs 9 0x739586b47094768498747154764287a173a1))).map Grid.toRows)
private def box27810_0_gram0_run0 : Option (Grid 12) := box27810_0_gram0_run0Rows.map Grid.ofRows
private theorem box27810_0_gram0_run0_eq : (box27810_0_start.bind (run row27810Orientation.signs 9 0x739586b47094768498747154764287a173a1)) = box27810_0_gram0_run0 := by decide +kernel

private theorem box27810_0_gram0_run : box27810_0_start.bind (run row27810Orientation.signs 9 0x739586b47094768498747154764287a173a1) = box27810_0_gram0_run0 :=
  box27810_0_gram0_run0_eq

private def box27810_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_0_gram0_run0 0 0 0 7 (148224440029372) false).map Grid.toRows)
private def box27810_0_gram0_left : Option (Grid 12) := box27810_0_gram0_leftRows.map Grid.ofRows
private theorem box27810_0_gram0_left_eq : splitChild? row27810Orientation.signs box27810_0_gram0_run0 0 0 0 7 (148224440029372) false = box27810_0_gram0_left := by decide +kernel

private def box27810_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_0_gram0_run0 0 0 0 7 (148224440029372) true).map Grid.toRows)
private def box27810_0_gram0_right : Option (Grid 12) := box27810_0_gram0_rightRows.map Grid.ofRows
private theorem box27810_0_gram0_right_eq : splitChild? row27810Orientation.signs box27810_0_gram0_run0 0 0 0 7 (148224440029372) true = box27810_0_gram0_right := by decide +kernel

private theorem box27810_0_gram1_run : box27810_0_gram0_left.bind (run row27810Orientation.signs 0 0x0) = box27810_0_gram0_left :=
  run_from_zero row27810Orientation.signs 0 box27810_0_gram0_left

private def box27810_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_0_gram0_left 0 0 0 7 (121350918549017) false).map Grid.toRows)
private def box27810_0_gram1_left : Option (Grid 12) := box27810_0_gram1_leftRows.map Grid.ofRows
private theorem box27810_0_gram1_left_eq : splitChild? row27810Orientation.signs box27810_0_gram0_left 0 0 0 7 (121350918549017) false = box27810_0_gram1_left := by decide +kernel

private def box27810_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_0_gram0_left 0 0 0 7 (121350918549017) true).map Grid.toRows)
private def box27810_0_gram1_right : Option (Grid 12) := box27810_0_gram1_rightRows.map Grid.ofRows
private theorem box27810_0_gram1_right_eq : splitChild? row27810Orientation.signs box27810_0_gram0_left 0 0 0 7 (121350918549017) true = box27810_0_gram1_right := by decide +kernel

private def box27810_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_0_gram1_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_0_gram2_run0 : Option (Grid 12) := box27810_0_gram2_run0Rows.map Grid.ofRows
private theorem box27810_0_gram2_run0_eq : (box27810_0_gram1_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_0_gram2_run0 := by decide +kernel

private theorem box27810_0_gram2_run : box27810_0_gram1_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_0_gram2_run0 :=
  box27810_0_gram2_run0_eq

def box27810_0_gram2 : Tree 12 := .close 1 0x7310
private theorem box27810_0_gram2_checked : box27810_0_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27810_0_gram2_run (by decide +kernel)

private def box27810_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_0_gram1_right.bind (run row27810Orientation.signs 5 0x70327031327073207310))).map Grid.toRows)
private def box27810_0_gram3_run0 : Option (Grid 12) := box27810_0_gram3_run0Rows.map Grid.ofRows
private theorem box27810_0_gram3_run0_eq : (box27810_0_gram1_right.bind (run row27810Orientation.signs 5 0x70327031327073207310)) = box27810_0_gram3_run0 := by decide +kernel

private theorem box27810_0_gram3_run : box27810_0_gram1_right.bind (run row27810Orientation.signs 5 0x70327031327073207310) = box27810_0_gram3_run0 :=
  box27810_0_gram3_run0_eq

def box27810_0_gram3 : Tree 12 := .close 5 0x70327031327073207310
private theorem box27810_0_gram3_checked : box27810_0_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27810_0_gram3_run (by decide +kernel)

def box27810_0_gram1 : Tree 12 := .split 0 0x0 0 7 (121350918549017) box27810_0_gram2 box27810_0_gram3
private theorem box27810_0_gram1_checked : box27810_0_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27810_0_gram1_run box27810_0_gram1_left_eq box27810_0_gram1_right_eq box27810_0_gram2_checked box27810_0_gram3_checked

private def box27810_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_0_gram0_right.bind (run row27810Orientation.signs 32 0x765476837682648284628271634082302130321086b963b9b3a996b84287218798b6739543758064607286427642a3715371827182302130321086b94287218776848064426096408640823021306320806482738073607232707320))).map Grid.toRows)
private def box27810_0_gram4_run0 : Option (Grid 12) := box27810_0_gram4_run0Rows.map Grid.ofRows
private theorem box27810_0_gram4_run0_eq : (box27810_0_gram0_right.bind (run row27810Orientation.signs 32 0x765476837682648284628271634082302130321086b963b9b3a996b84287218798b6739543758064607286427642a3715371827182302130321086b94287218776848064426096408640823021306320806482738073607232707320)) = box27810_0_gram4_run0 := by decide +kernel

private def box27810_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_0_gram4_run0.bind (run row27810Orientation.signs 14 0x765476837682648284628271634082302130321086b963b9b3a996b8))).map Grid.toRows)
private def box27810_0_gram4_run32 : Option (Grid 12) := box27810_0_gram4_run32Rows.map Grid.ofRows
private theorem box27810_0_gram4_run32_eq : (box27810_0_gram4_run0.bind (run row27810Orientation.signs 14 0x765476837682648284628271634082302130321086b963b9b3a996b8)) = box27810_0_gram4_run32 := by decide +kernel

private theorem box27810_0_gram4_run : box27810_0_gram0_right.bind (run row27810Orientation.signs 46 0x765476837682648284628271634082302130321086b963b9b3a996b84287218798b6739543758064607286427642a3715371827182302130321086b94287218776848064426096408640823021306320806482738073607232707320) = box27810_0_gram4_run32 :=
  run_from_eq row27810Orientation.signs 32 14 0x765476837682648284628271634082302130321086b963b9b3a996b84287218798b6739543758064607286427642a3715371827182302130321086b94287218776848064426096408640823021306320806482738073607232707320 box27810_0_gram4_run0_eq (box27810_0_gram4_run32_eq)

def box27810_0_gram4 : Tree 12 := .close 46 0x765476837682648284628271634082302130321086b963b9b3a996b84287218798b6739543758064607286427642a3715371827182302130321086b94287218776848064426096408640823021306320806482738073607232707320
private theorem box27810_0_gram4_checked : box27810_0_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27810_0_gram4_run (by decide +kernel)

def box27810_0_gram0 : Tree 12 := .split 9 0x739586b47094768498747154764287a173a1 0 7 (148224440029372) box27810_0_gram1 box27810_0_gram4
private theorem box27810_0_gram0_checked : box27810_0_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_0_start = true :=
  Tree.checkToFrom_split_eq box27810_0_gram0_run box27810_0_gram0_left_eq box27810_0_gram0_right_eq box27810_0_gram1_checked box27810_0_gram4_checked

def box27810_0 : CoherenceTree 12 := .box box27810_0_gram0

theorem box27810_0_checked : box27810_0.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27810_0_gram0)
    box27810_0_start_eq box27810_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
