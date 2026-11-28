module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box22773_1_start : Option (Grid 12) := box22773_1_startRows.map Grid.ofRows
private theorem box22773_1_start_eq : (some (angleStart row22773Pattern row22773Cuts (204526754952379, 204896190859312))) = box22773_1_start := by decide +kernel

private def box22773_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_start.bind (run row22773Orientation.signs 21 0x213061203210215384302130321021538051502121303210ba85a6942153b78185716490439021303210))).map Grid.toRows)
private def box22773_1_gram0_run0 : Option (Grid 12) := box22773_1_gram0_run0Rows.map Grid.ofRows
private theorem box22773_1_gram0_run0_eq : (box22773_1_start.bind (run row22773Orientation.signs 21 0x213061203210215384302130321021538051502121303210ba85a6942153b78185716490439021303210)) = box22773_1_gram0_run0 := by decide +kernel

private theorem box22773_1_gram0_run : box22773_1_start.bind (run row22773Orientation.signs 21 0x213061203210215384302130321021538051502121303210ba85a6942153b78185716490439021303210) = box22773_1_gram0_run0 :=
  box22773_1_gram0_run0_eq

private def box22773_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram0_run0 0 0 4 8 (-109085510449488) false).map Grid.toRows)
private def box22773_1_gram0_left : Option (Grid 12) := box22773_1_gram0_leftRows.map Grid.ofRows
private theorem box22773_1_gram0_left_eq : splitChild? row22773Orientation.signs box22773_1_gram0_run0 0 0 4 8 (-109085510449488) false = box22773_1_gram0_left := by decide +kernel

private def box22773_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram0_run0 0 0 4 8 (-109085510449488) true).map Grid.toRows)
private def box22773_1_gram0_right : Option (Grid 12) := box22773_1_gram0_rightRows.map Grid.ofRows
private theorem box22773_1_gram0_right_eq : splitChild? row22773Orientation.signs box22773_1_gram0_run0 0 0 4 8 (-109085510449488) true = box22773_1_gram0_right := by decide +kernel

private def box22773_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram0_left.bind (run row22773Orientation.signs 28 0x42b742b642a6a6b5b26465b0a690b210b064b052b251a051502121303210b4a84287b296b974976492a3215384b182713210b4a8a132b481))).map Grid.toRows)
private def box22773_1_gram1_run0 : Option (Grid 12) := box22773_1_gram1_run0Rows.map Grid.ofRows
private theorem box22773_1_gram1_run0_eq : (box22773_1_gram0_left.bind (run row22773Orientation.signs 28 0x42b742b642a6a6b5b26465b0a690b210b064b052b251a051502121303210b4a84287b296b974976492a3215384b182713210b4a8a132b481)) = box22773_1_gram1_run0 := by decide +kernel

private theorem box22773_1_gram1_run : box22773_1_gram0_left.bind (run row22773Orientation.signs 28 0x42b742b642a6a6b5b26465b0a690b210b064b052b251a051502121303210b4a84287b296b974976492a3215384b182713210b4a8a132b481) = box22773_1_gram1_run0 :=
  box22773_1_gram1_run0_eq

def box22773_1_gram1 : Tree 12 := .close 28 0x42b742b642a6a6b5b26465b0a690b210b064b052b251a051502121303210b4a84287b296b974976492a3215384b182713210b4a8a132b481
private theorem box22773_1_gram1_checked : box22773_1_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_1_gram1_run (by decide +kernel)

private def box22773_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram0_right.bind (run row22773Orientation.signs 22 0xa6b565a2a690a05143a2a132b251502121303210428792a382a3215321303210215321303210215321303210))).map Grid.toRows)
private def box22773_1_gram2_run0 : Option (Grid 12) := box22773_1_gram2_run0Rows.map Grid.ofRows
private theorem box22773_1_gram2_run0_eq : (box22773_1_gram0_right.bind (run row22773Orientation.signs 22 0xa6b565a2a690a05143a2a132b251502121303210428792a382a3215321303210215321303210215321303210)) = box22773_1_gram2_run0 := by decide +kernel

private theorem box22773_1_gram2_run : box22773_1_gram0_right.bind (run row22773Orientation.signs 22 0xa6b565a2a690a05143a2a132b251502121303210428792a382a3215321303210215321303210215321303210) = box22773_1_gram2_run0 :=
  box22773_1_gram2_run0_eq

private def box22773_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram2_run0 0 0 3 4 (114452778894119) false).map Grid.toRows)
private def box22773_1_gram2_left : Option (Grid 12) := box22773_1_gram2_leftRows.map Grid.ofRows
private theorem box22773_1_gram2_left_eq : splitChild? row22773Orientation.signs box22773_1_gram2_run0 0 0 3 4 (114452778894119) false = box22773_1_gram2_left := by decide +kernel

private def box22773_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram2_run0 0 0 3 4 (114452778894119) true).map Grid.toRows)
private def box22773_1_gram2_right : Option (Grid 12) := box22773_1_gram2_rightRows.map Grid.ofRows
private theorem box22773_1_gram2_right_eq : splitChild? row22773Orientation.signs box22773_1_gram2_run0 0 0 3 4 (114452778894119) true = box22773_1_gram2_right := by decide +kernel

private def box22773_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram2_left.bind (run row22773Orientation.signs 8 0xb052b296b941b4a5b47554a391435431))).map Grid.toRows)
private def box22773_1_gram3_run0 : Option (Grid 12) := box22773_1_gram3_run0Rows.map Grid.ofRows
private theorem box22773_1_gram3_run0_eq : (box22773_1_gram2_left.bind (run row22773Orientation.signs 8 0xb052b296b941b4a5b47554a391435431)) = box22773_1_gram3_run0 := by decide +kernel

private theorem box22773_1_gram3_run : box22773_1_gram2_left.bind (run row22773Orientation.signs 8 0xb052b296b941b4a5b47554a391435431) = box22773_1_gram3_run0 :=
  box22773_1_gram3_run0_eq

private def box22773_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram3_run0 0 0 3 4 (78352794160797) false).map Grid.toRows)
private def box22773_1_gram3_left : Option (Grid 12) := box22773_1_gram3_leftRows.map Grid.ofRows
private theorem box22773_1_gram3_left_eq : splitChild? row22773Orientation.signs box22773_1_gram3_run0 0 0 3 4 (78352794160797) false = box22773_1_gram3_left := by decide +kernel

private def box22773_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_1_gram3_run0 0 0 3 4 (78352794160797) true).map Grid.toRows)
private def box22773_1_gram3_right : Option (Grid 12) := box22773_1_gram3_rightRows.map Grid.ofRows
private theorem box22773_1_gram3_right_eq : splitChild? row22773Orientation.signs box22773_1_gram3_run0 0 0 3 4 (78352794160797) true = box22773_1_gram3_right := by decide +kernel

private def box22773_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431))).map Grid.toRows)
private def box22773_1_gram4_run0 : Option (Grid 12) := box22773_1_gram4_run0Rows.map Grid.ofRows
private theorem box22773_1_gram4_run0_eq : (box22773_1_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431)) = box22773_1_gram4_run0 := by decide +kernel

private theorem box22773_1_gram4_run : box22773_1_gram3_left.bind (run row22773Orientation.signs 8 0x40b6b4a5b05454a35043405153415431) = box22773_1_gram4_run0 :=
  box22773_1_gram4_run0_eq

def box22773_1_gram4 : Tree 12 := .close 8 0x40b6b4a5b05454a35043405153415431
private theorem box22773_1_gram4_checked : box22773_1_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_1_gram4_run (by decide +kernel)

private def box22773_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram3_right.bind (run row22773Orientation.signs 8 0x40a6a6b5a04365b0a0b880b4b0644031))).map Grid.toRows)
private def box22773_1_gram5_run0 : Option (Grid 12) := box22773_1_gram5_run0Rows.map Grid.ofRows
private theorem box22773_1_gram5_run0_eq : (box22773_1_gram3_right.bind (run row22773Orientation.signs 8 0x40a6a6b5a04365b0a0b880b4b0644031)) = box22773_1_gram5_run0 := by decide +kernel

private theorem box22773_1_gram5_run : box22773_1_gram3_right.bind (run row22773Orientation.signs 8 0x40a6a6b5a04365b0a0b880b4b0644031) = box22773_1_gram5_run0 :=
  box22773_1_gram5_run0_eq

def box22773_1_gram5 : Tree 12 := .close 8 0x40a6a6b5a04365b0a0b880b4b0644031
private theorem box22773_1_gram5_checked : box22773_1_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_1_gram5_run (by decide +kernel)

def box22773_1_gram3 : Tree 12 := .split 8 0xb052b296b941b4a5b47554a391435431 3 4 (78352794160797) box22773_1_gram4 box22773_1_gram5
private theorem box22773_1_gram3_checked : box22773_1_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_1_gram3_run box22773_1_gram3_left_eq box22773_1_gram3_right_eq box22773_1_gram4_checked box22773_1_gram5_checked

private def box22773_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram2_right.bind (run row22773Orientation.signs 32 0x9064409360a26472a042904276b142a04290a640924092a642a6a6b5b1a571a4a064619365a263a261a2a042403142a06490a940a6409140a120a784a064914343a2a042423140316490a09642a3a04343a242314031))).map Grid.toRows)
private def box22773_1_gram6_run0 : Option (Grid 12) := box22773_1_gram6_run0Rows.map Grid.ofRows
private theorem box22773_1_gram6_run0_eq : (box22773_1_gram2_right.bind (run row22773Orientation.signs 32 0x9064409360a26472a042904276b142a04290a640924092a642a6a6b5b1a571a4a064619365a263a261a2a042403142a06490a940a6409140a120a784a064914343a2a042423140316490a09642a3a04343a242314031)) = box22773_1_gram6_run0 := by decide +kernel

private def box22773_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_1_gram6_run0.bind (run row22773Orientation.signs 11 0x9064409360a26472a042904276b142a04290a6409240))).map Grid.toRows)
private def box22773_1_gram6_run32 : Option (Grid 12) := box22773_1_gram6_run32Rows.map Grid.ofRows
private theorem box22773_1_gram6_run32_eq : (box22773_1_gram6_run0.bind (run row22773Orientation.signs 11 0x9064409360a26472a042904276b142a04290a6409240)) = box22773_1_gram6_run32 := by decide +kernel

private theorem box22773_1_gram6_run : box22773_1_gram2_right.bind (run row22773Orientation.signs 43 0x9064409360a26472a042904276b142a04290a640924092a642a6a6b5b1a571a4a064619365a263a261a2a042403142a06490a940a6409140a120a784a064914343a2a042423140316490a09642a3a04343a242314031) = box22773_1_gram6_run32 :=
  run_from_eq row22773Orientation.signs 32 11 0x9064409360a26472a042904276b142a04290a640924092a642a6a6b5b1a571a4a064619365a263a261a2a042403142a06490a940a6409140a120a784a064914343a2a042423140316490a09642a3a04343a242314031 box22773_1_gram6_run0_eq (box22773_1_gram6_run32_eq)

def box22773_1_gram6 : Tree 12 := .close 43 0x9064409360a26472a042904276b142a04290a640924092a642a6a6b5b1a571a4a064619365a263a261a2a042403142a06490a940a6409140a120a784a064914343a2a042423140316490a09642a3a04343a242314031
private theorem box22773_1_gram6_checked : box22773_1_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_1_gram6_run (by decide +kernel)

def box22773_1_gram2 : Tree 12 := .split 22 0xa6b565a2a690a05143a2a132b251502121303210428792a382a3215321303210215321303210215321303210 3 4 (114452778894119) box22773_1_gram3 box22773_1_gram6
private theorem box22773_1_gram2_checked : box22773_1_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_1_gram2_run box22773_1_gram2_left_eq box22773_1_gram2_right_eq box22773_1_gram3_checked box22773_1_gram6_checked

def box22773_1_gram0 : Tree 12 := .split 21 0x213061203210215384302130321021538051502121303210ba85a6942153b78185716490439021303210 4 8 (-109085510449488) box22773_1_gram1 box22773_1_gram2
private theorem box22773_1_gram0_checked : box22773_1_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_1_start = true :=
  Tree.checkToFrom_split_eq box22773_1_gram0_run box22773_1_gram0_left_eq box22773_1_gram0_right_eq box22773_1_gram1_checked box22773_1_gram2_checked

def box22773_1 : CoherenceTree 12 := .box box22773_1_gram0

theorem box22773_1_checked : box22773_1.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box22773_1_gram0)
    box22773_1_start_eq box22773_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
