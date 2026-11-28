module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22705_2_start : Option (Grid 12) := box22705_2_startRows.map Grid.ofRows
private theorem box22705_2_start_eq : (some (angleStart row22705Pattern row22705Cuts (205635062673177, 206004498580110))) = box22705_2_start := by decide +kernel

private def box22705_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_start.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b083215398a2a13221303210b3a592a3b583a253215321303210b3a521303210b064b583b083215380515021426021303210b3a5b5732153537173513251649021303210))).map Grid.toRows)
private def box22705_2_gram0_run0 : Option (Grid 12) := box22705_2_gram0_run0Rows.map Grid.ofRows
private theorem box22705_2_gram0_run0_eq : (box22705_2_start.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b083215398a2a13221303210b3a592a3b583a253215321303210b3a521303210b064b583b083215380515021426021303210b3a5b5732153537173513251649021303210)) = box22705_2_gram0_run0 := by decide +kernel

private def box22705_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_gram0_run0.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b0832153))).map Grid.toRows)
private def box22705_2_gram0_run32 : Option (Grid 12) := box22705_2_gram0_run32Rows.map Grid.ofRows
private theorem box22705_2_gram0_run32_eq : (box22705_2_gram0_run0.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b0832153)) = box22705_2_gram0_run32 := by decide +kernel

private def box22705_2_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_gram0_run32.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a2))).map Grid.toRows)
private def box22705_2_gram0_run64 : Option (Grid 12) := box22705_2_gram0_run64Rows.map Grid.ofRows
private theorem box22705_2_gram0_run64_eq : (box22705_2_gram0_run32.bind (run row22705Orientation.signs 32 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a2)) = box22705_2_gram0_run64 := by decide +kernel

private def box22705_2_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_gram0_run64.bind (run row22705Orientation.signs 22 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130))).map Grid.toRows)
private def box22705_2_gram0_run96 : Option (Grid 12) := box22705_2_gram0_run96Rows.map Grid.ofRows
private theorem box22705_2_gram0_run96_eq : (box22705_2_gram0_run64.bind (run row22705Orientation.signs 22 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130)) = box22705_2_gram0_run96 := by decide +kernel

private theorem box22705_2_gram0_run : box22705_2_start.bind (run row22705Orientation.signs 118 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b083215398a2a13221303210b3a592a3b583a253215321303210b3a521303210b064b583b083215380515021426021303210b3a5b5732153537173513251649021303210) = box22705_2_gram0_run96 :=
  run_from_eq row22705Orientation.signs 32 86 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b083215398a2a13221303210b3a592a3b583a253215321303210b3a521303210b064b583b083215380515021426021303210b3a5b5732153537173513251649021303210 box22705_2_gram0_run0_eq (run_from_eq row22705Orientation.signs 32 54 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b0832153 box22705_2_gram0_run32_eq (run_from_eq row22705Orientation.signs 32 22 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a2 box22705_2_gram0_run64_eq (box22705_2_gram0_run96_eq)))

private def box22705_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_2_gram0_run96 0 0 4 8 (-119263267099689) false).map Grid.toRows)
private def box22705_2_gram0_left : Option (Grid 12) := box22705_2_gram0_leftRows.map Grid.ofRows
private theorem box22705_2_gram0_left_eq : splitChild? row22705Orientation.signs box22705_2_gram0_run96 0 0 4 8 (-119263267099689) false = box22705_2_gram0_left := by decide +kernel

private def box22705_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_2_gram0_run96 0 0 4 8 (-119263267099689) true).map Grid.toRows)
private def box22705_2_gram0_right : Option (Grid 12) := box22705_2_gram0_rightRows.map Grid.ofRows
private theorem box22705_2_gram0_right_eq : splitChild? row22705Orientation.signs box22705_2_gram0_run96 0 0 4 8 (-119263267099689) true = box22705_2_gram0_right := by decide +kernel

private def box22705_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_gram0_left.bind (run row22705Orientation.signs 30 0x40a9a9b840b790b670a4a7849874a783b08373b2a0b270b240b2b3a2b042a0426042b73240b197b064b073b042b084906490b960b460b940b2403210))).map Grid.toRows)
private def box22705_2_gram1_run0 : Option (Grid 12) := box22705_2_gram1_run0Rows.map Grid.ofRows
private theorem box22705_2_gram1_run0_eq : (box22705_2_gram0_left.bind (run row22705Orientation.signs 30 0x40a9a9b840b790b670a4a7849874a783b08373b2a0b270b240b2b3a2b042a0426042b73240b197b064b073b042b084906490b960b460b940b2403210)) = box22705_2_gram1_run0 := by decide +kernel

private theorem box22705_2_gram1_run : box22705_2_gram0_left.bind (run row22705Orientation.signs 30 0x40a9a9b840b790b670a4a7849874a783b08373b2a0b270b240b2b3a2b042a0426042b73240b197b064b073b042b084906490b960b460b940b2403210) = box22705_2_gram1_run0 :=
  box22705_2_gram1_run0_eq

def box22705_2_gram1 : Tree 12 := .close 30 0x40a9a9b840b790b670a4a7849874a783b08373b2a0b270b240b2b3a2b042a0426042b73240b197b064b073b042b084906490b960b460b940b2403210
private theorem box22705_2_gram1_checked : box22705_2_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box22705_2_gram1_run (by decide +kernel)

private def box22705_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_2_gram0_right.bind (run row22705Orientation.signs 20 0x731070b471a4a783b083a75373b2a1b270b2b3a2a142b732a13240b1537173b0b460b24021303210))).map Grid.toRows)
private def box22705_2_gram2_run0 : Option (Grid 12) := box22705_2_gram2_run0Rows.map Grid.ofRows
private theorem box22705_2_gram2_run0_eq : (box22705_2_gram0_right.bind (run row22705Orientation.signs 20 0x731070b471a4a783b083a75373b2a1b270b2b3a2a142b732a13240b1537173b0b460b24021303210)) = box22705_2_gram2_run0 := by decide +kernel

private theorem box22705_2_gram2_run : box22705_2_gram0_right.bind (run row22705Orientation.signs 20 0x731070b471a4a783b083a75373b2a1b270b2b3a2a142b732a13240b1537173b0b460b24021303210) = box22705_2_gram2_run0 :=
  box22705_2_gram2_run0_eq

def box22705_2_gram2 : Tree 12 := .close 20 0x731070b471a4a783b083a75373b2a1b270b2b3a2a142b732a13240b1537173b0b460b24021303210
private theorem box22705_2_gram2_checked : box22705_2_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box22705_2_gram2_run (by decide +kernel)

def box22705_2_gram0 : Tree 12 := .split 118 0x80b9a3b8b19842b721b771b470b460b4b264b064b083a25370b2b3a2b14298b064b042b06490b960b4602130321080b9a3b891b8b19842b760b4b264b06498b39183b083a253b3a2b1426490b960b460b940b13021303210a3b8a0b842b760b4b264b064b083a2532153b3a264b06490b46080b9a3b842b760b4b26498b3b083b3a242b7b264321080b942b7b1a5b264b296738592a3a2535371a0515021b960b940213032107385b083215398a2a13221303210b3a592a3b583a253215321303210b3a521303210b064b583b083215380515021426021303210b3a5b5732153537173513251649021303210 4 8 (-119263267099689) box22705_2_gram1 box22705_2_gram2
private theorem box22705_2_gram0_checked : box22705_2_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_2_start = true :=
  Tree.checkToFrom_split_eq box22705_2_gram0_run box22705_2_gram0_left_eq box22705_2_gram0_right_eq box22705_2_gram1_checked box22705_2_gram2_checked

def box22705_2 : CoherenceTree 12 := .box box22705_2_gram0

theorem box22705_2_checked : box22705_2.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22705_2_gram0)
    box22705_2_start_eq box22705_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
