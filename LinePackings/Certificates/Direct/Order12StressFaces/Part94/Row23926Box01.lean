module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box23926_1_start : Option (Grid 12) := box23926_1_startRows.map Grid.ofRows
private theorem box23926_1_start_eq : (some (angleStart row23926Pattern row23926Cuts (204526754952379, 205265626766245))) = box23926_1_start := by decide +kernel

private def box23926_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_start.bind (run row23926Orientation.signs 15 0x50212130321021303210213032102130321042b67385b765b06240612160))).map Grid.toRows)
private def box23926_1_gram0_run0 : Option (Grid 12) := box23926_1_gram0_run0Rows.map Grid.ofRows
private theorem box23926_1_gram0_run0_eq : (box23926_1_start.bind (run row23926Orientation.signs 15 0x50212130321021303210213032102130321042b67385b765b06240612160)) = box23926_1_gram0_run0 := by decide +kernel

private theorem box23926_1_gram0_run : box23926_1_start.bind (run row23926Orientation.signs 15 0x50212130321021303210213032102130321042b67385b765b06240612160) = box23926_1_gram0_run0 :=
  box23926_1_gram0_run0_eq

private def box23926_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_1_gram0_run0 0 0 0 5 (161281676435763) false).map Grid.toRows)
private def box23926_1_gram0_left : Option (Grid 12) := box23926_1_gram0_leftRows.map Grid.ofRows
private theorem box23926_1_gram0_left_eq : splitChild? row23926Orientation.signs box23926_1_gram0_run0 0 0 0 5 (161281676435763) false = box23926_1_gram0_left := by decide +kernel

private def box23926_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_1_gram0_run0 0 0 0 5 (161281676435763) true).map Grid.toRows)
private def box23926_1_gram0_right : Option (Grid 12) := box23926_1_gram0_rightRows.map Grid.ofRows
private theorem box23926_1_gram0_right_eq : splitChild? row23926Orientation.signs box23926_1_gram0_run0 0 0 0 5 (161281676435763) true = box23926_1_gram0_right := by decide +kernel

private def box23926_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_gram0_left.bind (run row23926Orientation.signs 28 0x742074a994a7978597a4985370537532743242614061432142b09460216021305320612032107385b0526052753240515021546021505310))).map Grid.toRows)
private def box23926_1_gram1_run0 : Option (Grid 12) := box23926_1_gram1_run0Rows.map Grid.ofRows
private theorem box23926_1_gram1_run0_eq : (box23926_1_gram0_left.bind (run row23926Orientation.signs 28 0x742074a994a7978597a4985370537532743242614061432142b09460216021305320612032107385b0526052753240515021546021505310)) = box23926_1_gram1_run0 := by decide +kernel

private theorem box23926_1_gram1_run : box23926_1_gram0_left.bind (run row23926Orientation.signs 28 0x742074a994a7978597a4985370537532743242614061432142b09460216021305320612032107385b0526052753240515021546021505310) = box23926_1_gram1_run0 :=
  box23926_1_gram1_run0_eq

def box23926_1_gram1 : Tree 12 := .close 28 0x742074a994a7978597a4985370537532743242614061432142b09460216021305320612032107385b0526052753240515021546021505310
private theorem box23926_1_gram1_checked : box23926_1_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_1_gram1_run (by decide +kernel)

private def box23926_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_gram0_right.bind (run row23926Orientation.signs 3 0x703242b0b052))).map Grid.toRows)
private def box23926_1_gram2_run0 : Option (Grid 12) := box23926_1_gram2_run0Rows.map Grid.ofRows
private theorem box23926_1_gram2_run0_eq : (box23926_1_gram0_right.bind (run row23926Orientation.signs 3 0x703242b0b052)) = box23926_1_gram2_run0 := by decide +kernel

private theorem box23926_1_gram2_run : box23926_1_gram0_right.bind (run row23926Orientation.signs 3 0x703242b0b052) = box23926_1_gram2_run0 :=
  box23926_1_gram2_run0_eq

private def box23926_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_1_gram2_run0 0 0 0 5 (183273651601004) false).map Grid.toRows)
private def box23926_1_gram2_left : Option (Grid 12) := box23926_1_gram2_leftRows.map Grid.ofRows
private theorem box23926_1_gram2_left_eq : splitChild? row23926Orientation.signs box23926_1_gram2_run0 0 0 0 5 (183273651601004) false = box23926_1_gram2_left := by decide +kernel

private def box23926_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_1_gram2_run0 0 0 0 5 (183273651601004) true).map Grid.toRows)
private def box23926_1_gram2_right : Option (Grid 12) := box23926_1_gram2_rightRows.map Grid.ofRows
private theorem box23926_1_gram2_right_eq : splitChild? row23926Orientation.signs box23926_1_gram2_run0 0 0 0 5 (183273651601004) true = box23926_1_gram2_right := by decide +kernel

private def box23926_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_gram2_left.bind (run row23926Orientation.signs 25 0x74a994a797a4975375329460742074a994a7738597a497537053753264b042b094607420321073857053b052605221505310))).map Grid.toRows)
private def box23926_1_gram3_run0 : Option (Grid 12) := box23926_1_gram3_run0Rows.map Grid.ofRows
private theorem box23926_1_gram3_run0_eq : (box23926_1_gram2_left.bind (run row23926Orientation.signs 25 0x74a994a797a4975375329460742074a994a7738597a497537053753264b042b094607420321073857053b052605221505310)) = box23926_1_gram3_run0 := by decide +kernel

private theorem box23926_1_gram3_run : box23926_1_gram2_left.bind (run row23926Orientation.signs 25 0x74a994a797a4975375329460742074a994a7738597a497537053753264b042b094607420321073857053b052605221505310) = box23926_1_gram3_run0 :=
  box23926_1_gram3_run0_eq

def box23926_1_gram3 : Tree 12 := .close 25 0x74a994a797a4975375329460742074a994a7738597a497537053753264b042b094607420321073857053b052605221505310
private theorem box23926_1_gram3_checked : box23926_1_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_1_gram3_run (by decide +kernel)

private def box23926_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_gram2_right.bind (run row23926Orientation.signs 32 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4b73274324061435194b064b042b0b310321074a961b597a4975354b2b1527432406194b064b043b042b0b960b160216032107385b352b0526052215054205310))).map Grid.toRows)
private def box23926_1_gram4_run0 : Option (Grid 12) := box23926_1_gram4_run0Rows.map Grid.ofRows
private theorem box23926_1_gram4_run0_eq : (box23926_1_gram2_right.bind (run row23926Orientation.signs 32 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4b73274324061435194b064b042b0b310321074a961b597a4975354b2b1527432406194b064b043b042b0b960b160216032107385b352b0526052215054205310)) = box23926_1_gram4_run0 := by decide +kernel

private def box23926_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_1_gram4_run0.bind (run row23926Orientation.signs 16 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4))).map Grid.toRows)
private def box23926_1_gram4_run32 : Option (Grid 12) := box23926_1_gram4_run32Rows.map Grid.ofRows
private theorem box23926_1_gram4_run32_eq : (box23926_1_gram4_run0.bind (run row23926Orientation.signs 16 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4)) = box23926_1_gram4_run32 := by decide +kernel

private theorem box23926_1_gram4_run : box23926_1_gram2_right.bind (run row23926Orientation.signs 48 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4b73274324061435194b064b042b0b310321074a961b597a4975354b2b1527432406194b064b043b042b0b960b160216032107385b352b0526052215054205310) = box23926_1_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 16 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4b73274324061435194b064b042b0b310321074a961b597a4975354b2b1527432406194b064b043b042b0b960b160216032107385b352b0526052215054205310 box23926_1_gram4_run0_eq (box23926_1_gram4_run32_eq)

def box23926_1_gram4 : Tree 12 := .close 48 0x764276b064b042b07640742074a994a7b79570b497a49460742074a970b497a4b73274324061435194b064b042b0b310321074a961b597a4975354b2b1527432406194b064b043b042b0b960b160216032107385b352b0526052215054205310
private theorem box23926_1_gram4_checked : box23926_1_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box23926_1_gram4_run (by decide +kernel)

def box23926_1_gram2 : Tree 12 := .split 3 0x703242b0b052 0 5 (183273651601004) box23926_1_gram3 box23926_1_gram4
private theorem box23926_1_gram2_checked : box23926_1_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_1_gram2_run box23926_1_gram2_left_eq box23926_1_gram2_right_eq box23926_1_gram3_checked box23926_1_gram4_checked

def box23926_1_gram0 : Tree 12 := .split 15 0x50212130321021303210213032102130321042b67385b765b06240612160 0 5 (161281676435763) box23926_1_gram1 box23926_1_gram2
private theorem box23926_1_gram0_checked : box23926_1_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_1_start = true :=
  Tree.checkToFrom_split_eq box23926_1_gram0_run box23926_1_gram0_left_eq box23926_1_gram0_right_eq box23926_1_gram1_checked box23926_1_gram2_checked

def box23926_1 : CoherenceTree 12 := .box box23926_1_gram0

theorem box23926_1_checked : box23926_1.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box23926_1_gram0)
    box23926_1_start_eq box23926_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
