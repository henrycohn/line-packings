module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box23926_0_start : Option (Grid 12) := box23926_0_startRows.map Grid.ofRows
private theorem box23926_0_start_eq : (some (angleStart row23926Pattern row23926Cuts (203787883138514, 204526754952379))) = box23926_0_start := by decide +kernel

private def box23926_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_start.bind (run row23926Orientation.signs 32 0xb09873857532b960b098738575325021b96021303210b098b96021303210b09873857532b96021303210b0987385b96021303210b09880515021b9609460b9402130321042b6b0649853b062406194602160))).map Grid.toRows)
private def box23926_0_gram0_run0 : Option (Grid 12) := box23926_0_gram0_run0Rows.map Grid.ofRows
private theorem box23926_0_gram0_run0_eq : (box23926_0_start.bind (run row23926Orientation.signs 32 0xb09873857532b960b098738575325021b96021303210b098b96021303210b09873857532b96021303210b0987385b96021303210b09880515021b9609460b9402130321042b6b0649853b062406194602160)) = box23926_0_gram0_run0 := by decide +kernel

private def box23926_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram0_run0.bind (run row23926Orientation.signs 9 0xb09873857532b960b098738575325021b960))).map Grid.toRows)
private def box23926_0_gram0_run32 : Option (Grid 12) := box23926_0_gram0_run32Rows.map Grid.ofRows
private theorem box23926_0_gram0_run32_eq : (box23926_0_gram0_run0.bind (run row23926Orientation.signs 9 0xb09873857532b960b098738575325021b960)) = box23926_0_gram0_run32 := by decide +kernel

private theorem box23926_0_gram0_run : box23926_0_start.bind (run row23926Orientation.signs 41 0xb09873857532b960b098738575325021b96021303210b098b96021303210b09873857532b96021303210b0987385b96021303210b09880515021b9609460b9402130321042b6b0649853b062406194602160) = box23926_0_gram0_run32 :=
  run_from_eq row23926Orientation.signs 32 9 0xb09873857532b960b098738575325021b96021303210b098b96021303210b09873857532b96021303210b0987385b96021303210b09880515021b9609460b9402130321042b6b0649853b062406194602160 box23926_0_gram0_run0_eq (box23926_0_gram0_run32_eq)

private def box23926_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_0_gram0_run32 0 0 0 5 (160321683726825) false).map Grid.toRows)
private def box23926_0_gram0_left : Option (Grid 12) := box23926_0_gram0_leftRows.map Grid.ofRows
private theorem box23926_0_gram0_left_eq : splitChild? row23926Orientation.signs box23926_0_gram0_run32 0 0 0 5 (160321683726825) false = box23926_0_gram0_left := by decide +kernel

private def box23926_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_0_gram0_run32 0 0 0 5 (160321683726825) true).map Grid.toRows)
private def box23926_0_gram0_right : Option (Grid 12) := box23926_0_gram0_rightRows.map Grid.ofRows
private theorem box23926_0_gram0_right_eq : splitChild? row23926Orientation.signs box23926_0_gram0_run32 0 0 0 5 (160321683726825) true = box23926_0_gram0_right := by decide +kernel

private def box23926_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram0_left.bind (run row23926Orientation.signs 32 0x90b8987597a498538053b0527532743242614321502142b0b96094602160213053206120321074a9b0989785738598538053b0526052753240515021b960546021505310))).map Grid.toRows)
private def box23926_0_gram1_run0 : Option (Grid 12) := box23926_0_gram1_run0Rows.map Grid.ofRows
private theorem box23926_0_gram1_run0_eq : (box23926_0_gram0_left.bind (run row23926Orientation.signs 32 0x90b8987597a498538053b0527532743242614321502142b0b96094602160213053206120321074a9b0989785738598538053b0526052753240515021b960546021505310)) = box23926_0_gram1_run0 := by decide +kernel

private def box23926_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram1_run0.bind (run row23926Orientation.signs 2 0x90b89875))).map Grid.toRows)
private def box23926_0_gram1_run32 : Option (Grid 12) := box23926_0_gram1_run32Rows.map Grid.ofRows
private theorem box23926_0_gram1_run32_eq : (box23926_0_gram1_run0.bind (run row23926Orientation.signs 2 0x90b89875)) = box23926_0_gram1_run32 := by decide +kernel

private theorem box23926_0_gram1_run : box23926_0_gram0_left.bind (run row23926Orientation.signs 34 0x90b8987597a498538053b0527532743242614321502142b0b96094602160213053206120321074a9b0989785738598538053b0526052753240515021b960546021505310) = box23926_0_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 2 0x90b8987597a498538053b0527532743242614321502142b0b96094602160213053206120321074a9b0989785738598538053b0526052753240515021b960546021505310 box23926_0_gram1_run0_eq (box23926_0_gram1_run32_eq)

def box23926_0_gram1 : Tree 12 := .close 34 0x90b8987597a498538053b0527532743242614321502142b0b96094602160213053206120321074a9b0989785738598538053b0526052753240515021b960546021505310
private theorem box23926_0_gram1_checked : box23926_0_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_0_gram1_run (by decide +kernel)

private def box23926_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram0_right.bind (run row23926Orientation.signs 2 0x42b0b052))).map Grid.toRows)
private def box23926_0_gram2_run0 : Option (Grid 12) := box23926_0_gram2_run0Rows.map Grid.ofRows
private theorem box23926_0_gram2_run0_eq : (box23926_0_gram0_right.bind (run row23926Orientation.signs 2 0x42b0b052)) = box23926_0_gram2_run0 := by decide +kernel

private theorem box23926_0_gram2_run : box23926_0_gram0_right.bind (run row23926Orientation.signs 2 0x42b0b052) = box23926_0_gram2_run0 :=
  box23926_0_gram2_run0_eq

private def box23926_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_0_gram2_run0 0 0 0 5 (182424219339602) false).map Grid.toRows)
private def box23926_0_gram2_left : Option (Grid 12) := box23926_0_gram2_leftRows.map Grid.ofRows
private theorem box23926_0_gram2_left_eq : splitChild? row23926Orientation.signs box23926_0_gram2_run0 0 0 0 5 (182424219339602) false = box23926_0_gram2_left := by decide +kernel

private def box23926_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_0_gram2_run0 0 0 0 5 (182424219339602) true).map Grid.toRows)
private def box23926_0_gram2_right : Option (Grid 12) := box23926_0_gram2_rightRows.map Grid.ofRows
private theorem box23926_0_gram2_right_eq : splitChild? row23926Orientation.signs box23926_0_gram2_run0 0 0 0 5 (182424219339602) true = box23926_0_gram2_right := by decide +kernel

private def box23926_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram2_left.bind (run row23926Orientation.signs 17 0x742074a994a797a497537532406164b042b0946074207385705370b2b05260525310))).map Grid.toRows)
private def box23926_0_gram3_run0 : Option (Grid 12) := box23926_0_gram3_run0Rows.map Grid.ofRows
private theorem box23926_0_gram3_run0_eq : (box23926_0_gram2_left.bind (run row23926Orientation.signs 17 0x742074a994a797a497537532406164b042b0946074207385705370b2b05260525310)) = box23926_0_gram3_run0 := by decide +kernel

private theorem box23926_0_gram3_run : box23926_0_gram2_left.bind (run row23926Orientation.signs 17 0x742074a994a797a497537532406164b042b0946074207385705370b2b05260525310) = box23926_0_gram3_run0 :=
  box23926_0_gram3_run0_eq

def box23926_0_gram3 : Tree 12 := .close 17 0x742074a994a797a497537532406164b042b0946074207385705370b2b05260525310
private theorem box23926_0_gram3_checked : box23926_0_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_0_gram3_run (by decide +kernel)

private def box23926_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_0_gram2_right.bind (run row23926Orientation.signs 20 0x7642764074a994a797a4975376b2b73274327032406194b064b043b042b0b960b352b05260525310))).map Grid.toRows)
private def box23926_0_gram4_run0 : Option (Grid 12) := box23926_0_gram4_run0Rows.map Grid.ofRows
private theorem box23926_0_gram4_run0_eq : (box23926_0_gram2_right.bind (run row23926Orientation.signs 20 0x7642764074a994a797a4975376b2b73274327032406194b064b043b042b0b960b352b05260525310)) = box23926_0_gram4_run0 := by decide +kernel

private theorem box23926_0_gram4_run : box23926_0_gram2_right.bind (run row23926Orientation.signs 20 0x7642764074a994a797a4975376b2b73274327032406194b064b043b042b0b960b352b05260525310) = box23926_0_gram4_run0 :=
  box23926_0_gram4_run0_eq

def box23926_0_gram4 : Tree 12 := .close 20 0x7642764074a994a797a4975376b2b73274327032406194b064b043b042b0b960b352b05260525310
private theorem box23926_0_gram4_checked : box23926_0_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box23926_0_gram4_run (by decide +kernel)

def box23926_0_gram2 : Tree 12 := .split 2 0x42b0b052 0 5 (182424219339602) box23926_0_gram3 box23926_0_gram4
private theorem box23926_0_gram2_checked : box23926_0_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_0_gram2_run box23926_0_gram2_left_eq box23926_0_gram2_right_eq box23926_0_gram3_checked box23926_0_gram4_checked

def box23926_0_gram0 : Tree 12 := .split 41 0xb09873857532b960b098738575325021b96021303210b098b96021303210b09873857532b96021303210b0987385b96021303210b09880515021b9609460b9402130321042b6b0649853b062406194602160 0 5 (160321683726825) box23926_0_gram1 box23926_0_gram2
private theorem box23926_0_gram0_checked : box23926_0_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_0_start = true :=
  Tree.checkToFrom_split_eq box23926_0_gram0_run box23926_0_gram0_left_eq box23926_0_gram0_right_eq box23926_0_gram1_checked box23926_0_gram2_checked

def box23926_0 : CoherenceTree 12 := .box box23926_0_gram0

theorem box23926_0_checked : box23926_0.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box23926_0_gram0)
    box23926_0_start_eq box23926_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
