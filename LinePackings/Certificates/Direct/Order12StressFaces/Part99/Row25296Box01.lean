module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25296Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25296 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25296_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25296Pattern row25296Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box25296_1_start : Option (Grid 12) := box25296_1_startRows.map Grid.ofRows
private theorem box25296_1_start_eq : (some (angleStart row25296Pattern row25296Cuts (204526754952379, 204896190859312))) = box25296_1_start := by decide +kernel

private def box25296_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_1_start.bind (run row25296Orientation.signs 26 0x82612180617482617621218082612130321082713271826186717541762121303210b184b6745493915390433271763175312160))).map Grid.toRows)
private def box25296_1_gram0_run0 : Option (Grid 12) := box25296_1_gram0_run0Rows.map Grid.ofRows
private theorem box25296_1_gram0_run0_eq : (box25296_1_start.bind (run row25296Orientation.signs 26 0x82612180617482617621218082612130321082713271826186717541762121303210b184b6745493915390433271763175312160)) = box25296_1_gram0_run0 := by decide +kernel

private theorem box25296_1_gram0_run : box25296_1_start.bind (run row25296Orientation.signs 26 0x82612180617482617621218082612130321082713271826186717541762121303210b184b6745493915390433271763175312160) = box25296_1_gram0_run0 :=
  box25296_1_gram0_run0_eq

private def box25296_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_1_gram0_run0 0 0 3 11 (110324860391599) false).map Grid.toRows)
private def box25296_1_gram0_left : Option (Grid 12) := box25296_1_gram0_leftRows.map Grid.ofRows
private theorem box25296_1_gram0_left_eq : splitChild? row25296Orientation.signs box25296_1_gram0_run0 0 0 3 11 (110324860391599) false = box25296_1_gram0_left := by decide +kernel

private def box25296_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_1_gram0_run0 0 0 3 11 (110324860391599) true).map Grid.toRows)
private def box25296_1_gram0_right : Option (Grid 12) := box25296_1_gram0_rightRows.map Grid.ofRows
private theorem box25296_1_gram0_right_eq : splitChild? row25296Orientation.signs box25296_1_gram0_run0 0 0 3 11 (110324860391599) true = box25296_1_gram0_right := by decide +kernel

private def box25296_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_1_gram0_left.bind (run row25296Orientation.signs 14 0xb17661746074b082b68186717621b1946174b083b1737621b4802180))).map Grid.toRows)
private def box25296_1_gram1_run0 : Option (Grid 12) := box25296_1_gram1_run0Rows.map Grid.ofRows
private theorem box25296_1_gram1_run0_eq : (box25296_1_gram0_left.bind (run row25296Orientation.signs 14 0xb17661746074b082b68186717621b1946174b083b1737621b4802180)) = box25296_1_gram1_run0 := by decide +kernel

private theorem box25296_1_gram1_run : box25296_1_gram0_left.bind (run row25296Orientation.signs 14 0xb17661746074b082b68186717621b1946174b083b1737621b4802180) = box25296_1_gram1_run0 :=
  box25296_1_gram1_run0_eq

private def box25296_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_1_gram1_run0 0 0 4 11 (-73176610593092) false).map Grid.toRows)
private def box25296_1_gram1_left : Option (Grid 12) := box25296_1_gram1_leftRows.map Grid.ofRows
private theorem box25296_1_gram1_left_eq : splitChild? row25296Orientation.signs box25296_1_gram1_run0 0 0 4 11 (-73176610593092) false = box25296_1_gram1_left := by decide +kernel

private def box25296_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25296Orientation.signs box25296_1_gram1_run0 0 0 4 11 (-73176610593092) true).map Grid.toRows)
private def box25296_1_gram1_right : Option (Grid 12) := box25296_1_gram1_rightRows.map Grid.ofRows
private theorem box25296_1_gram1_right_eq : splitChild? row25296Orientation.signs box25296_1_gram1_run0 0 0 4 11 (-73176610593092) true = box25296_1_gram1_right := by decide +kernel

private def box25296_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_1_gram1_left.bind (run row25296Orientation.signs 6 0x61b7b694b194b681b4809640))).map Grid.toRows)
private def box25296_1_gram2_run0 : Option (Grid 12) := box25296_1_gram2_run0Rows.map Grid.ofRows
private theorem box25296_1_gram2_run0_eq : (box25296_1_gram1_left.bind (run row25296Orientation.signs 6 0x61b7b694b194b681b4809640)) = box25296_1_gram2_run0 := by decide +kernel

private theorem box25296_1_gram2_run : box25296_1_gram1_left.bind (run row25296Orientation.signs 6 0x61b7b694b194b681b4809640) = box25296_1_gram2_run0 :=
  box25296_1_gram2_run0_eq

def box25296_1_gram2 : Tree 12 := .close 6 0x61b7b694b194b681b4809640
private theorem box25296_1_gram2_checked : box25296_1_gram2.checkToFrom row25296Orientation.signs (fun _ => false) box25296_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box25296_1_gram2_run (by decide +kernel)

private def box25296_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_1_gram1_right.bind (run row25296Orientation.signs 20 0x503153b95094b5745043547175b99741b5405476917696b45093b671b04197b4b194b674b174b074))).map Grid.toRows)
private def box25296_1_gram3_run0 : Option (Grid 12) := box25296_1_gram3_run0Rows.map Grid.ofRows
private theorem box25296_1_gram3_run0_eq : (box25296_1_gram1_right.bind (run row25296Orientation.signs 20 0x503153b95094b5745043547175b99741b5405476917696b45093b671b04197b4b194b674b174b074)) = box25296_1_gram3_run0 := by decide +kernel

private theorem box25296_1_gram3_run : box25296_1_gram1_right.bind (run row25296Orientation.signs 20 0x503153b95094b5745043547175b99741b5405476917696b45093b671b04197b4b194b674b174b074) = box25296_1_gram3_run0 :=
  box25296_1_gram3_run0_eq

def box25296_1_gram3 : Tree 12 := .close 20 0x503153b95094b5745043547175b99741b5405476917696b45093b671b04197b4b194b674b174b074
private theorem box25296_1_gram3_checked : box25296_1_gram3.checkToFrom row25296Orientation.signs (fun _ => false) box25296_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box25296_1_gram3_run (by decide +kernel)

def box25296_1_gram1 : Tree 12 := .split 14 0xb17661746074b082b68186717621b1946174b083b1737621b4802180 4 11 (-73176610593092) box25296_1_gram2 box25296_1_gram3
private theorem box25296_1_gram1_checked : box25296_1_gram1.checkToFrom row25296Orientation.signs (fun _ => false) box25296_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box25296_1_gram1_run box25296_1_gram1_left_eq box25296_1_gram1_right_eq box25296_1_gram2_checked box25296_1_gram3_checked

private def box25296_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25296_1_gram0_right.bind (run row25296Orientation.signs 22 0x20b770b2b072b271b240b430b1304276b176b674b2746174b074b483b273b073b04332714231762121803210))).map Grid.toRows)
private def box25296_1_gram4_run0 : Option (Grid 12) := box25296_1_gram4_run0Rows.map Grid.ofRows
private theorem box25296_1_gram4_run0_eq : (box25296_1_gram0_right.bind (run row25296Orientation.signs 22 0x20b770b2b072b271b240b430b1304276b176b674b2746174b074b483b273b073b04332714231762121803210)) = box25296_1_gram4_run0 := by decide +kernel

private theorem box25296_1_gram4_run : box25296_1_gram0_right.bind (run row25296Orientation.signs 22 0x20b770b2b072b271b240b430b1304276b176b674b2746174b074b483b273b073b04332714231762121803210) = box25296_1_gram4_run0 :=
  box25296_1_gram4_run0_eq

def box25296_1_gram4 : Tree 12 := .close 22 0x20b770b2b072b271b240b430b1304276b176b674b2746174b074b483b273b073b04332714231762121803210
private theorem box25296_1_gram4_checked : box25296_1_gram4.checkToFrom row25296Orientation.signs (fun _ => false) box25296_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box25296_1_gram4_run (by decide +kernel)

def box25296_1_gram0 : Tree 12 := .split 26 0x82612180617482617621218082612130321082713271826186717541762121303210b184b6745493915390433271763175312160 3 11 (110324860391599) box25296_1_gram1 box25296_1_gram4
private theorem box25296_1_gram0_checked : box25296_1_gram0.checkToFrom row25296Orientation.signs (fun _ => false) box25296_1_start = true :=
  Tree.checkToFrom_split_eq box25296_1_gram0_run box25296_1_gram0_left_eq box25296_1_gram0_right_eq box25296_1_gram1_checked box25296_1_gram4_checked

def box25296_1 : CoherenceTree 12 := .box box25296_1_gram0

theorem box25296_1_checked : box25296_1.withAngles row25296Pattern row25296Orientation.signs row25296Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25296Pattern) (s := row25296Orientation.signs) (cuts := row25296Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box25296_1_gram0)
    box25296_1_start_eq box25296_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
