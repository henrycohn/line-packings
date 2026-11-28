module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box25296_2_start : Option (Grid 12) := box25296_2_startRows.map Grid.ofRows
private theorem box25296_2_start_eq : (some (angleStart row25296Pattern row25296Cuts (204896190859312, 205265626766245))) = box25296_2_start := by decide +kernel

private def box25296_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_start.bind (run row25296Orientation.signs 32 0x617482617621218061748261762121806174826176212180617482617621218061748261762121808261b274617486717621218082612130321032712130321086718271327175417621823021303210b184b6745493915390433271763175312160))).map Grid.toRows)
private def box25296_2_gram0_run0 : Option (Grid 12) := box25296_2_gram0_run0Rows.map Grid.ofRows
private theorem box25296_2_gram0_run0_eq : (box25296_2_start.bind (run row25296Orientation.signs 32 0x617482617621218061748261762121806174826176212180617482617621218061748261762121808261b274617486717621218082612130321032712130321086718271327175417621823021303210b184b6745493915390433271763175312160)) = box25296_2_gram0_run0 := by decide +kernel

private def box25296_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram0_run0.bind (run row25296Orientation.signs 17 0x61748261762121806174826176212180617482617621218061748261762121806174))).map Grid.toRows)
private def box25296_2_gram0_run32 : Option (Grid 12) := box25296_2_gram0_run32Rows.map Grid.ofRows
private theorem box25296_2_gram0_run32_eq : (box25296_2_gram0_run0.bind (run row25296Orientation.signs 17 0x61748261762121806174826176212180617482617621218061748261762121806174)) = box25296_2_gram0_run32 := by decide +kernel

private theorem box25296_2_gram0_run : box25296_2_start.bind (run row25296Orientation.signs 49 0x617482617621218061748261762121806174826176212180617482617621218061748261762121808261b274617486717621218082612130321032712130321086718271327175417621823021303210b184b6745493915390433271763175312160) = box25296_2_gram0_run32 :=
  run_from_eq row25296Orientation.signs 32 17 0x617482617621218061748261762121806174826176212180617482617621218061748261762121808261b274617486717621218082612130321032712130321086718271327175417621823021303210b184b6745493915390433271763175312160 box25296_2_gram0_run0_eq (box25296_2_gram0_run32_eq)

private def box25296_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_2_gram0_run32 0 0 3 11 (111046945961443) false).map Grid.toRows)
private def box25296_2_gram0_left : Option (Grid 12) := box25296_2_gram0_leftRows.map Grid.ofRows
private theorem box25296_2_gram0_left_eq : splitChild? row25296Orientation.signs box25296_2_gram0_run32 0 0 3 11 (111046945961443) false = box25296_2_gram0_left := by decide +kernel

private def box25296_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_2_gram0_run32 0 0 3 11 (111046945961443) true).map Grid.toRows)
private def box25296_2_gram0_right : Option (Grid 12) := box25296_2_gram0_rightRows.map Grid.ofRows
private theorem box25296_2_gram0_right_eq : splitChild? row25296Orientation.signs box25296_2_gram0_run32 0 0 3 11 (111046945961443) true = box25296_2_gram0_right := by decide +kernel

private def box25296_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram0_left.bind (run row25296Orientation.signs 32 0xb176617476212180617482617621b68021806174607486718261762160212180617482617621218061748671826176212180b194617482617621b48021806174b083b173b0728671826176212180))).map Grid.toRows)
private def box25296_2_gram1_run0 : Option (Grid 12) := box25296_2_gram1_run0Rows.map Grid.ofRows
private theorem box25296_2_gram1_run0_eq : (box25296_2_gram0_left.bind (run row25296Orientation.signs 32 0xb176617476212180617482617621b68021806174607486718261762160212180617482617621218061748671826176212180b194617482617621b48021806174b083b173b0728671826176212180)) = box25296_2_gram1_run0 := by decide +kernel

private def box25296_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram1_run0.bind (run row25296Orientation.signs 7 0xb176617476212180617482617621))).map Grid.toRows)
private def box25296_2_gram1_run32 : Option (Grid 12) := box25296_2_gram1_run32Rows.map Grid.ofRows
private theorem box25296_2_gram1_run32_eq : (box25296_2_gram1_run0.bind (run row25296Orientation.signs 7 0xb176617476212180617482617621)) = box25296_2_gram1_run32 := by decide +kernel

private theorem box25296_2_gram1_run : box25296_2_gram0_left.bind (run row25296Orientation.signs 39 0xb176617476212180617482617621b68021806174607486718261762160212180617482617621218061748671826176212180b194617482617621b48021806174b083b173b0728671826176212180) = box25296_2_gram1_run32 :=
  run_from_eq row25296Orientation.signs 32 7 0xb176617476212180617482617621b68021806174607486718261762160212180617482617621218061748671826176212180b194617482617621b48021806174b083b173b0728671826176212180 box25296_2_gram1_run0_eq (box25296_2_gram1_run32_eq)

private def box25296_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_2_gram1_run32 0 0 4 11 (-73568066325620) false).map Grid.toRows)
private def box25296_2_gram1_left : Option (Grid 12) := box25296_2_gram1_leftRows.map Grid.ofRows
private theorem box25296_2_gram1_left_eq : splitChild? row25296Orientation.signs box25296_2_gram1_run32 0 0 4 11 (-73568066325620) false = box25296_2_gram1_left := by decide +kernel

private def box25296_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_2_gram1_run32 0 0 4 11 (-73568066325620) true).map Grid.toRows)
private def box25296_2_gram1_right : Option (Grid 12) := box25296_2_gram1_rightRows.map Grid.ofRows
private theorem box25296_2_gram1_right_eq : splitChild? row25296Orientation.signs box25296_2_gram1_run32 0 0 4 11 (-73568066325620) true = box25296_2_gram1_right := by decide +kernel

private def box25296_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram1_left.bind (run row25296Orientation.signs 5 0x61b7b694b194b6819640))).map Grid.toRows)
private def box25296_2_gram2_run0 : Option (Grid 12) := box25296_2_gram2_run0Rows.map Grid.ofRows
private theorem box25296_2_gram2_run0_eq : (box25296_2_gram1_left.bind (run row25296Orientation.signs 5 0x61b7b694b194b6819640)) = box25296_2_gram2_run0 := by decide +kernel

private theorem box25296_2_gram2_run : box25296_2_gram1_left.bind (run row25296Orientation.signs 5 0x61b7b694b194b6819640) = box25296_2_gram2_run0 :=
  box25296_2_gram2_run0_eq

def box25296_2_gram2 : Tree 12 := .close 5 0x61b7b694b194b6819640
private theorem box25296_2_gram2_checked : box25296_2_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_2_gram2_run (by decide +kernel)

private def box25296_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram1_right.bind (run row25296Orientation.signs 18 0x9541543153b9b574547175b99741b5405476917696b4b6745093b04197b4b194b174b074))).map Grid.toRows)
private def box25296_2_gram3_run0 : Option (Grid 12) := box25296_2_gram3_run0Rows.map Grid.ofRows
private theorem box25296_2_gram3_run0_eq : (box25296_2_gram1_right.bind (run row25296Orientation.signs 18 0x9541543153b9b574547175b99741b5405476917696b4b6745093b04197b4b194b174b074)) = box25296_2_gram3_run0 := by decide +kernel

private theorem box25296_2_gram3_run : box25296_2_gram1_right.bind (run row25296Orientation.signs 18 0x9541543153b9b574547175b99741b5405476917696b4b6745093b04197b4b194b174b074) = box25296_2_gram3_run0 :=
  box25296_2_gram3_run0_eq

def box25296_2_gram3 : Tree 12 := .close 18 0x9541543153b9b574547175b99741b5405476917696b4b6745093b04197b4b194b174b074
private theorem box25296_2_gram3_checked : box25296_2_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box25296_2_gram3_run (by decide +kernel)

def box25296_2_gram1 : Tree 12 := .split 39 0xb176617476212180617482617621b68021806174607486718261762160212180617482617621218061748671826176212180b194617482617621b48021806174b083b173b0728671826176212180 4 11 (-73568066325620) box25296_2_gram2 box25296_2_gram3
private theorem box25296_2_gram1_checked : box25296_2_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_2_gram1_run box25296_2_gram1_left_eq box25296_2_gram1_right_eq box25296_2_gram2_checked box25296_2_gram3_checked

private def box25296_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_2_gram0_right.bind (run row25296Orientation.signs 19 0x20b770b2b271b240b430b1304276b176b674b274b074b483b273b073b0434231762121803210))).map Grid.toRows)
private def box25296_2_gram4_run0 : Option (Grid 12) := box25296_2_gram4_run0Rows.map Grid.ofRows
private theorem box25296_2_gram4_run0_eq : (box25296_2_gram0_right.bind (run row25296Orientation.signs 19 0x20b770b2b271b240b430b1304276b176b674b274b074b483b273b073b0434231762121803210)) = box25296_2_gram4_run0 := by decide +kernel

private theorem box25296_2_gram4_run : box25296_2_gram0_right.bind (run row25296Orientation.signs 19 0x20b770b2b271b240b430b1304276b176b674b274b074b483b273b073b0434231762121803210) = box25296_2_gram4_run0 :=
  box25296_2_gram4_run0_eq

def box25296_2_gram4 : Tree 12 := .close 19 0x20b770b2b271b240b430b1304276b176b674b274b074b483b273b073b0434231762121803210
private theorem box25296_2_gram4_checked : box25296_2_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_2_gram4_run (by decide +kernel)

def box25296_2_gram0 : Tree 12 := .split 49 0x617482617621218061748261762121806174826176212180617482617621218061748261762121808261b274617486717621218082612130321032712130321086718271327175417621823021303210b184b6745493915390433271763175312160 3 11 (111046945961443) box25296_2_gram1 box25296_2_gram4
private theorem box25296_2_gram0_checked : box25296_2_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_2_start = true :=
  Tree.checkToFrom_split_eq box25296_2_gram0_run box25296_2_gram0_left_eq box25296_2_gram0_right_eq box25296_2_gram1_checked box25296_2_gram4_checked

def box25296_2 : CoherenceTree 12 := .box box25296_2_gram0

theorem box25296_2_checked : box25296_2.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box25296_2_gram0)
    box25296_2_start_eq box25296_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
