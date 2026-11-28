module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27921 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27921_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27921Pattern row27921Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box27921_0_start : Option (Grid 12) := box27921_0_startRows.map Grid.ofRows
private theorem box27921_0_start_eq : (some (angleStart row27921Pattern row27921Cuts (203787883138514, 204526754952379))) = box27921_0_start := by decide +kernel

private def box27921_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_0_start.bind (run row27921Orientation.signs 12 0xb083502171868064215064a861a8a1846184b093b1526152))).map Grid.toRows)
private def box27921_0_gram0_run0 : Option (Grid 12) := box27921_0_gram0_run0Rows.map Grid.ofRows
private theorem box27921_0_gram0_run0_eq : (box27921_0_start.bind (run row27921Orientation.signs 12 0xb083502171868064215064a861a8a1846184b093b1526152)) = box27921_0_gram0_run0 := by decide +kernel

private theorem box27921_0_gram0_run : box27921_0_start.bind (run row27921Orientation.signs 12 0xb083502171868064215064a861a8a1846184b093b1526152) = box27921_0_gram0_run0 :=
  box27921_0_gram0_run0_eq

private def box27921_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_0_gram0_run0 0 0 1 11 (98644334985235) false).map Grid.toRows)
private def box27921_0_gram0_left : Option (Grid 12) := box27921_0_gram0_leftRows.map Grid.ofRows
private theorem box27921_0_gram0_left_eq : splitChild? row27921Orientation.signs box27921_0_gram0_run0 0 0 1 11 (98644334985235) false = box27921_0_gram0_left := by decide +kernel

private def box27921_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_0_gram0_run0 0 0 1 11 (98644334985235) true).map Grid.toRows)
private def box27921_0_gram0_right : Option (Grid 12) := box27921_0_gram0_rightRows.map Grid.ofRows
private theorem box27921_0_gram0_right_eq : splitChild? row27921Orientation.signs box27921_0_gram0_run0 0 0 1 11 (98644334985235) true = box27921_0_gram0_right := by decide +kernel

private def box27921_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_0_gram0_left.bind (run row27921Orientation.signs 23 0xb310b064b481b451b031b16061a8a184608481b380b3b031b160608480b3b031b16061b054909450608480b3b031))).map Grid.toRows)
private def box27921_0_gram1_run0 : Option (Grid 12) := box27921_0_gram1_run0Rows.map Grid.ofRows
private theorem box27921_0_gram1_run0_eq : (box27921_0_gram0_left.bind (run row27921Orientation.signs 23 0xb310b064b481b451b031b16061a8a184608481b380b3b031b160608480b3b031b16061b054909450608480b3b031)) = box27921_0_gram1_run0 := by decide +kernel

private theorem box27921_0_gram1_run : box27921_0_gram0_left.bind (run row27921Orientation.signs 23 0xb310b064b481b451b031b16061a8a184608481b380b3b031b160608480b3b031b16061b054909450608480b3b031) = box27921_0_gram1_run0 :=
  box27921_0_gram1_run0_eq

def box27921_0_gram1 : Tree 12 := .close 23 0xb310b064b481b451b031b16061a8a184608481b380b3b031b160608480b3b031b16061b054909450608480b3b031
private theorem box27921_0_gram1_checked : box27921_0_gram1.checkToFrom row27921Orientation.signs (fun _ => false) box27921_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27921_0_gram1_run (by decide +kernel)

private def box27921_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_0_gram0_right.bind (run row27921Orientation.signs 13 0xb184b451b184b4513210a574b0535091a7815471719591b3b481))).map Grid.toRows)
private def box27921_0_gram2_run0 : Option (Grid 12) := box27921_0_gram2_run0Rows.map Grid.ofRows
private theorem box27921_0_gram2_run0_eq : (box27921_0_gram0_right.bind (run row27921Orientation.signs 13 0xb184b451b184b4513210a574b0535091a7815471719591b3b481)) = box27921_0_gram2_run0 := by decide +kernel

private theorem box27921_0_gram2_run : box27921_0_gram0_right.bind (run row27921Orientation.signs 13 0xb184b451b184b4513210a574b0535091a7815471719591b3b481) = box27921_0_gram2_run0 :=
  box27921_0_gram2_run0_eq

private def box27921_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_0_gram2_run0 0 0 1 11 (138503993624419) false).map Grid.toRows)
private def box27921_0_gram2_left : Option (Grid 12) := box27921_0_gram2_leftRows.map Grid.ofRows
private theorem box27921_0_gram2_left_eq : splitChild? row27921Orientation.signs box27921_0_gram2_run0 0 0 1 11 (138503993624419) false = box27921_0_gram2_left := by decide +kernel

private def box27921_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27921Orientation.signs box27921_0_gram2_run0 0 0 1 11 (138503993624419) true).map Grid.toRows)
private def box27921_0_gram2_right : Option (Grid 12) := box27921_0_gram2_rightRows.map Grid.ofRows
private theorem box27921_0_gram2_right_eq : splitChild? row27921Orientation.signs box27921_0_gram2_run0 0 0 1 11 (138503993624419) true = box27921_0_gram2_right := by decide +kernel

private def box27921_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_0_gram2_left.bind (run row27921Orientation.signs 23 0xb26565b352b3b263b2536532534143b032b06310b2a663b460b4b064a2536310a3b9a3b843b860b4ba84b451b031))).map Grid.toRows)
private def box27921_0_gram3_run0 : Option (Grid 12) := box27921_0_gram3_run0Rows.map Grid.ofRows
private theorem box27921_0_gram3_run0_eq : (box27921_0_gram2_left.bind (run row27921Orientation.signs 23 0xb26565b352b3b263b2536532534143b032b06310b2a663b460b4b064a2536310a3b9a3b843b860b4ba84b451b031)) = box27921_0_gram3_run0 := by decide +kernel

private theorem box27921_0_gram3_run : box27921_0_gram2_left.bind (run row27921Orientation.signs 23 0xb26565b352b3b263b2536532534143b032b06310b2a663b460b4b064a2536310a3b9a3b843b860b4ba84b451b031) = box27921_0_gram3_run0 :=
  box27921_0_gram3_run0_eq

def box27921_0_gram3 : Tree 12 := .close 23 0xb26565b352b3b263b2536532534143b032b06310b2a663b460b4b064a2536310a3b9a3b843b860b4ba84b451b031
private theorem box27921_0_gram3_checked : box27921_0_gram3.checkToFrom row27921Orientation.signs (fun _ => false) box27921_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27921_0_gram3_run (by decide +kernel)

private def box27921_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27921_0_gram2_right.bind (run row27921Orientation.signs 6 0x754171b5b17571b4b781b451))).map Grid.toRows)
private def box27921_0_gram4_run0 : Option (Grid 12) := box27921_0_gram4_run0Rows.map Grid.ofRows
private theorem box27921_0_gram4_run0_eq : (box27921_0_gram2_right.bind (run row27921Orientation.signs 6 0x754171b5b17571b4b781b451)) = box27921_0_gram4_run0 := by decide +kernel

private theorem box27921_0_gram4_run : box27921_0_gram2_right.bind (run row27921Orientation.signs 6 0x754171b5b17571b4b781b451) = box27921_0_gram4_run0 :=
  box27921_0_gram4_run0_eq

def box27921_0_gram4 : Tree 12 := .close 6 0x754171b5b17571b4b781b451
private theorem box27921_0_gram4_checked : box27921_0_gram4.checkToFrom row27921Orientation.signs (fun _ => false) box27921_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27921_0_gram4_run (by decide +kernel)

def box27921_0_gram2 : Tree 12 := .split 13 0xb184b451b184b4513210a574b0535091a7815471719591b3b481 1 11 (138503993624419) box27921_0_gram3 box27921_0_gram4
private theorem box27921_0_gram2_checked : box27921_0_gram2.checkToFrom row27921Orientation.signs (fun _ => false) box27921_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27921_0_gram2_run box27921_0_gram2_left_eq box27921_0_gram2_right_eq box27921_0_gram3_checked box27921_0_gram4_checked

def box27921_0_gram0 : Tree 12 := .split 12 0xb083502171868064215064a861a8a1846184b093b1526152 1 11 (98644334985235) box27921_0_gram1 box27921_0_gram2
private theorem box27921_0_gram0_checked : box27921_0_gram0.checkToFrom row27921Orientation.signs (fun _ => false) box27921_0_start = true :=
  Tree.checkToFrom_split_eq box27921_0_gram0_run box27921_0_gram0_left_eq box27921_0_gram0_right_eq box27921_0_gram1_checked box27921_0_gram2_checked

def box27921_0 : CoherenceTree 12 := .box box27921_0_gram0

theorem box27921_0_checked : box27921_0.withAngles row27921Pattern row27921Orientation.signs row27921Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27921Pattern) (s := row27921Orientation.signs) (cuts := row27921Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box27921_0_gram0)
    box27921_0_start_eq box27921_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
