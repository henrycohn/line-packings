module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27929_1_start : Option (Grid 12) := box27929_1_startRows.map Grid.ofRows
private theorem box27929_1_start_eq : (some (angleStart row27929Pattern row27929Cuts (204526754952379, 204896190859312))) = box27929_1_start := by decide +kernel

private def box27929_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_1_start.bind (run row27929Orientation.signs 27 0x213064a932b694a6b632321064a994a62130321064a994a62130321064a975b894a6213064a932b694a664a985a19470a184b6537092))).map Grid.toRows)
private def box27929_1_gram0_run0 : Option (Grid 12) := box27929_1_gram0_run0Rows.map Grid.ofRows
private theorem box27929_1_gram0_run0_eq : (box27929_1_start.bind (run row27929Orientation.signs 27 0x213064a932b694a6b632321064a994a62130321064a994a62130321064a975b894a6213064a932b694a664a985a19470a184b6537092)) = box27929_1_gram0_run0 := by decide +kernel

private theorem box27929_1_gram0_run : box27929_1_start.bind (run row27929Orientation.signs 27 0x213064a932b694a6b632321064a994a62130321064a994a62130321064a975b894a6213064a932b694a664a985a19470a184b6537092) = box27929_1_gram0_run0 :=
  box27929_1_gram0_run0_eq

private def box27929_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_1_gram0_run0 0 0 3 7 (94780900056724) false).map Grid.toRows)
private def box27929_1_gram0_left : Option (Grid 12) := box27929_1_gram0_leftRows.map Grid.ofRows
private theorem box27929_1_gram0_left_eq : splitChild? row27929Orientation.signs box27929_1_gram0_run0 0 0 3 7 (94780900056724) false = box27929_1_gram0_left := by decide +kernel

private def box27929_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_1_gram0_run0 0 0 3 7 (94780900056724) true).map Grid.toRows)
private def box27929_1_gram0_right : Option (Grid 12) := box27929_1_gram0_rightRows.map Grid.ofRows
private theorem box27929_1_gram0_right_eq : splitChild? row27929Orientation.signs box27929_1_gram0_run0 0 0 3 7 (94780900056724) true = box27929_1_gram0_right := by decide +kernel

private def box27929_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_1_gram0_left.bind (run row27929Orientation.signs 19 0x64a8862161b58293b632b1323210213032b6b63232102130321054a885b776b375b321303210))).map Grid.toRows)
private def box27929_1_gram1_run0 : Option (Grid 12) := box27929_1_gram1_run0Rows.map Grid.ofRows
private theorem box27929_1_gram1_run0_eq : (box27929_1_gram0_left.bind (run row27929Orientation.signs 19 0x64a8862161b58293b632b1323210213032b6b63232102130321054a885b776b375b321303210)) = box27929_1_gram1_run0 := by decide +kernel

private theorem box27929_1_gram1_run : box27929_1_gram0_left.bind (run row27929Orientation.signs 19 0x64a8862161b58293b632b1323210213032b6b63232102130321054a885b776b375b321303210) = box27929_1_gram1_run0 :=
  box27929_1_gram1_run0_eq

private def box27929_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_1_gram1_run0 0 0 0 7 (62799988973358) false).map Grid.toRows)
private def box27929_1_gram1_left : Option (Grid 12) := box27929_1_gram1_leftRows.map Grid.ofRows
private theorem box27929_1_gram1_left_eq : splitChild? row27929Orientation.signs box27929_1_gram1_run0 0 0 0 7 (62799988973358) false = box27929_1_gram1_left := by decide +kernel

private def box27929_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_1_gram1_run0 0 0 0 7 (62799988973358) true).map Grid.toRows)
private def box27929_1_gram1_right : Option (Grid 12) := box27929_1_gram1_rightRows.map Grid.ofRows
private theorem box27929_1_gram1_right_eq : splitChild? row27929Orientation.signs box27929_1_gram1_run0 0 0 0 7 (62799988973358) true = box27929_1_gram1_right := by decide +kernel

private def box27929_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_1_gram1_left.bind (run row27929Orientation.signs 2 0x75417130))).map Grid.toRows)
private def box27929_1_gram2_run0 : Option (Grid 12) := box27929_1_gram2_run0Rows.map Grid.ofRows
private theorem box27929_1_gram2_run0_eq : (box27929_1_gram1_left.bind (run row27929Orientation.signs 2 0x75417130)) = box27929_1_gram2_run0 := by decide +kernel

private theorem box27929_1_gram2_run : box27929_1_gram1_left.bind (run row27929Orientation.signs 2 0x75417130) = box27929_1_gram2_run0 :=
  box27929_1_gram2_run0_eq

def box27929_1_gram2 : Tree 12 := .close 2 0x75417130
private theorem box27929_1_gram2_checked : box27929_1_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27929_1_gram2_run (by decide +kernel)

private def box27929_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_1_gram1_right.bind (run row27929Orientation.signs 28 0x543143212130321053b743b7429732b621b694a673b561b5b475b375b1756175715454817541647054a885b7607360727632768175417130))).map Grid.toRows)
private def box27929_1_gram3_run0 : Option (Grid 12) := box27929_1_gram3_run0Rows.map Grid.ofRows
private theorem box27929_1_gram3_run0_eq : (box27929_1_gram1_right.bind (run row27929Orientation.signs 28 0x543143212130321053b743b7429732b621b694a673b561b5b475b375b1756175715454817541647054a885b7607360727632768175417130)) = box27929_1_gram3_run0 := by decide +kernel

private theorem box27929_1_gram3_run : box27929_1_gram1_right.bind (run row27929Orientation.signs 28 0x543143212130321053b743b7429732b621b694a673b561b5b475b375b1756175715454817541647054a885b7607360727632768175417130) = box27929_1_gram3_run0 :=
  box27929_1_gram3_run0_eq

def box27929_1_gram3 : Tree 12 := .close 28 0x543143212130321053b743b7429732b621b694a673b561b5b475b375b1756175715454817541647054a885b7607360727632768175417130
private theorem box27929_1_gram3_checked : box27929_1_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27929_1_gram3_run (by decide +kernel)

def box27929_1_gram1 : Tree 12 := .split 19 0x64a8862161b58293b632b1323210213032b6b63232102130321054a885b776b375b321303210 0 7 (62799988973358) box27929_1_gram2 box27929_1_gram3
private theorem box27929_1_gram1_checked : box27929_1_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_1_gram1_run box27929_1_gram1_left_eq box27929_1_gram1_right_eq box27929_1_gram2_checked box27929_1_gram3_checked

private def box27929_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_1_gram0_right.bind (run row27929Orientation.signs 9 0x312032878293321032878293213073203210))).map Grid.toRows)
private def box27929_1_gram4_run0 : Option (Grid 12) := box27929_1_gram4_run0Rows.map Grid.ofRows
private theorem box27929_1_gram4_run0_eq : (box27929_1_gram0_right.bind (run row27929Orientation.signs 9 0x312032878293321032878293213073203210)) = box27929_1_gram4_run0 := by decide +kernel

private theorem box27929_1_gram4_run : box27929_1_gram0_right.bind (run row27929Orientation.signs 9 0x312032878293321032878293213073203210) = box27929_1_gram4_run0 :=
  box27929_1_gram4_run0_eq

def box27929_1_gram4 : Tree 12 := .close 9 0x312032878293321032878293213073203210
private theorem box27929_1_gram4_checked : box27929_1_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27929_1_gram4_run (by decide +kernel)

def box27929_1_gram0 : Tree 12 := .split 27 0x213064a932b694a6b632321064a994a62130321064a994a62130321064a975b894a6213064a932b694a664a985a19470a184b6537092 3 7 (94780900056724) box27929_1_gram1 box27929_1_gram4
private theorem box27929_1_gram0_checked : box27929_1_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_1_start = true :=
  Tree.checkToFrom_split_eq box27929_1_gram0_run box27929_1_gram0_left_eq box27929_1_gram0_right_eq box27929_1_gram1_checked box27929_1_gram4_checked

def box27929_1 : CoherenceTree 12 := .box box27929_1_gram0

theorem box27929_1_checked : box27929_1.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27929_1_gram0)
    box27929_1_start_eq box27929_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
