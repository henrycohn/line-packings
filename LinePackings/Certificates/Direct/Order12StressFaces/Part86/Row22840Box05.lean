module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22840Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22840 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22840_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22840Pattern row22840Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22840_5_start : Option (Grid 12) := box22840_5_startRows.map Grid.ofRows
private theorem box22840_5_start_eq : (some (angleStart row22840Pattern row22840Cuts (208590549928640, 208959985835573))) = box22840_5_start := by decide +kernel

private def box22840_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_start.bind (run row22840Orientation.signs 32 0x21739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a184215332402130321043a9a69421534371a53132702130))).map Grid.toRows)
private def box22840_5_gram0_run0 : Option (Grid 12) := box22840_5_gram0_run0Rows.map Grid.ofRows
private theorem box22840_5_gram0_run0_eq : (box22840_5_start.bind (run row22840Orientation.signs 32 0x21739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a184215332402130321043a9a69421534371a53132702130)) = box22840_5_gram0_run0 := by decide +kernel

private def box22840_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram0_run0.bind (run row22840Orientation.signs 12 0x217391434321213032102173213032102173213032102173))).map Grid.toRows)
private def box22840_5_gram0_run32 : Option (Grid 12) := box22840_5_gram0_run32Rows.map Grid.ofRows
private theorem box22840_5_gram0_run32_eq : (box22840_5_gram0_run0.bind (run row22840Orientation.signs 12 0x217391434321213032102173213032102173213032102173)) = box22840_5_gram0_run32 := by decide +kernel

private theorem box22840_5_gram0_run : box22840_5_start.bind (run row22840Orientation.signs 44 0x21739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a184215332402130321043a9a69421534371a53132702130) = box22840_5_gram0_run32 :=
  run_from_eq row22840Orientation.signs 32 12 0x21739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a184215332402130321043a9a69421534371a53132702130 box22840_5_gram0_run0_eq (box22840_5_gram0_run32_eq)

private def box22840_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram0_run32 0 0 1 9 (138909703774619) false).map Grid.toRows)
private def box22840_5_gram0_left : Option (Grid 12) := box22840_5_gram0_leftRows.map Grid.ofRows
private theorem box22840_5_gram0_left_eq : splitChild? row22840Orientation.signs box22840_5_gram0_run32 0 0 1 9 (138909703774619) false = box22840_5_gram0_left := by decide +kernel

private def box22840_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram0_run32 0 0 1 9 (138909703774619) true).map Grid.toRows)
private def box22840_5_gram0_right : Option (Grid 12) := box22840_5_gram0_rightRows.map Grid.ofRows
private theorem box22840_5_gram0_right_eq : splitChild? row22840Orientation.signs box22840_5_gram0_run32 0 0 1 9 (138909703774619) true = box22840_5_gram0_right := by decide +kernel

private def box22840_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram0_left.bind (run row22840Orientation.signs 11 0x73212130321073947194217391434391432121303210))).map Grid.toRows)
private def box22840_5_gram1_run0 : Option (Grid 12) := box22840_5_gram1_run0Rows.map Grid.ofRows
private theorem box22840_5_gram1_run0_eq : (box22840_5_gram0_left.bind (run row22840Orientation.signs 11 0x73212130321073947194217391434391432121303210)) = box22840_5_gram1_run0 := by decide +kernel

private theorem box22840_5_gram1_run : box22840_5_gram0_left.bind (run row22840Orientation.signs 11 0x73212130321073947194217391434391432121303210) = box22840_5_gram1_run0 :=
  box22840_5_gram1_run0_eq

def box22840_5_gram1 : Tree 12 := .close 11 0x73212130321073947194217391434391432121303210
private theorem box22840_5_gram1_checked : box22840_5_gram1.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box22840_5_gram1_run (by decide +kernel)

private def box22840_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram0_right.bind (run row22840Orientation.signs 20 0x21732130321021732130321021732130321021733210217321303210217321303210217321303210))).map Grid.toRows)
private def box22840_5_gram2_run0 : Option (Grid 12) := box22840_5_gram2_run0Rows.map Grid.ofRows
private theorem box22840_5_gram2_run0_eq : (box22840_5_gram0_right.bind (run row22840Orientation.signs 20 0x21732130321021732130321021732130321021733210217321303210217321303210217321303210)) = box22840_5_gram2_run0 := by decide +kernel

private theorem box22840_5_gram2_run : box22840_5_gram0_right.bind (run row22840Orientation.signs 20 0x21732130321021732130321021732130321021733210217321303210217321303210217321303210) = box22840_5_gram2_run0 :=
  box22840_5_gram2_run0_eq

private def box22840_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram2_run0 0 0 1 9 (173934844805096) false).map Grid.toRows)
private def box22840_5_gram2_left : Option (Grid 12) := box22840_5_gram2_leftRows.map Grid.ofRows
private theorem box22840_5_gram2_left_eq : splitChild? row22840Orientation.signs box22840_5_gram2_run0 0 0 1 9 (173934844805096) false = box22840_5_gram2_left := by decide +kernel

private def box22840_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram2_run0 0 0 1 9 (173934844805096) true).map Grid.toRows)
private def box22840_5_gram2_right : Option (Grid 12) := box22840_5_gram2_rightRows.map Grid.ofRows
private theorem box22840_5_gram2_right_eq : splitChild? row22840Orientation.signs box22840_5_gram2_run0 0 0 1 9 (173934844805096) true = box22840_5_gram2_right := by decide +kernel

private def box22840_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram2_left.bind (run row22840Orientation.signs 2 0x73217194))).map Grid.toRows)
private def box22840_5_gram3_run0 : Option (Grid 12) := box22840_5_gram3_run0Rows.map Grid.ofRows
private theorem box22840_5_gram3_run0_eq : (box22840_5_gram2_left.bind (run row22840Orientation.signs 2 0x73217194)) = box22840_5_gram3_run0 := by decide +kernel

private theorem box22840_5_gram3_run : box22840_5_gram2_left.bind (run row22840Orientation.signs 2 0x73217194) = box22840_5_gram3_run0 :=
  box22840_5_gram3_run0_eq

def box22840_5_gram3 : Tree 12 := .close 2 0x73217194
private theorem box22840_5_gram3_checked : box22840_5_gram3.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box22840_5_gram3_run (by decide +kernel)

private def box22840_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram2_right.bind (run row22840Orientation.signs 32 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217370312130321071942173614221303210))).map Grid.toRows)
private def box22840_5_gram4_run0 : Option (Grid 12) := box22840_5_gram4_run0Rows.map Grid.ofRows
private theorem box22840_5_gram4_run0_eq : (box22840_5_gram2_right.bind (run row22840Orientation.signs 32 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217370312130321071942173614221303210)) = box22840_5_gram4_run0 := by decide +kernel

private def box22840_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram4_run0.bind (run row22840Orientation.signs 7 0x2173213032102173213032102173))).map Grid.toRows)
private def box22840_5_gram4_run32 : Option (Grid 12) := box22840_5_gram4_run32Rows.map Grid.ofRows
private theorem box22840_5_gram4_run32_eq : (box22840_5_gram4_run0.bind (run row22840Orientation.signs 7 0x2173213032102173213032102173)) = box22840_5_gram4_run32 := by decide +kernel

private theorem box22840_5_gram4_run : box22840_5_gram2_right.bind (run row22840Orientation.signs 39 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217370312130321071942173614221303210) = box22840_5_gram4_run32 :=
  run_from_eq row22840Orientation.signs 32 7 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217370312130321071942173614221303210 box22840_5_gram4_run0_eq (box22840_5_gram4_run32_eq)

private def box22840_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram4_run32 0 0 1 9 (191447415320334) false).map Grid.toRows)
private def box22840_5_gram4_left : Option (Grid 12) := box22840_5_gram4_leftRows.map Grid.ofRows
private theorem box22840_5_gram4_left_eq : splitChild? row22840Orientation.signs box22840_5_gram4_run32 0 0 1 9 (191447415320334) false = box22840_5_gram4_left := by decide +kernel

private def box22840_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22840Orientation.signs box22840_5_gram4_run32 0 0 1 9 (191447415320334) true).map Grid.toRows)
private def box22840_5_gram4_right : Option (Grid 12) := box22840_5_gram4_rightRows.map Grid.ofRows
private theorem box22840_5_gram4_right_eq : splitChild? row22840Orientation.signs box22840_5_gram4_run32 0 0 1 9 (191447415320334) true = box22840_5_gram4_right := by decide +kernel

private def box22840_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram4_left.bind (run row22840Orientation.signs 10 0x7021217021303210217370323271703173217194))).map Grid.toRows)
private def box22840_5_gram5_run0 : Option (Grid 12) := box22840_5_gram5_run0Rows.map Grid.ofRows
private theorem box22840_5_gram5_run0_eq : (box22840_5_gram4_left.bind (run row22840Orientation.signs 10 0x7021217021303210217370323271703173217194)) = box22840_5_gram5_run0 := by decide +kernel

private theorem box22840_5_gram5_run : box22840_5_gram4_left.bind (run row22840Orientation.signs 10 0x7021217021303210217370323271703173217194) = box22840_5_gram5_run0 :=
  box22840_5_gram5_run0_eq

def box22840_5_gram5 : Tree 12 := .close 10 0x7021217021303210217370323271703173217194
private theorem box22840_5_gram5_checked : box22840_5_gram5.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box22840_5_gram5_run (by decide +kernel)

private def box22840_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram4_right.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a681857173212130321061a9b7958173217387a186a195a1a571732121303210a69773948173217387a14371543176902130321061a9a194719421734391903121303210))).map Grid.toRows)
private def box22840_5_gram6_run0 : Option (Grid 12) := box22840_5_gram6_run0Rows.map Grid.ofRows
private theorem box22840_5_gram6_run0_eq : (box22840_5_gram4_right.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a681857173212130321061a9b7958173217387a186a195a1a571732121303210a69773948173217387a14371543176902130321061a9a194719421734391903121303210)) = box22840_5_gram6_run0 := by decide +kernel

private def box22840_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram6_run0.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a6818571))).map Grid.toRows)
private def box22840_5_gram6_run32 : Option (Grid 12) := box22840_5_gram6_run32Rows.map Grid.ofRows
private theorem box22840_5_gram6_run32_eq : (box22840_5_gram6_run0.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a6818571)) = box22840_5_gram6_run32 := by decide +kernel

private def box22840_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram6_run32.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a2716541))).map Grid.toRows)
private def box22840_5_gram6_run64 : Option (Grid 12) := box22840_5_gram6_run64Rows.map Grid.ofRows
private theorem box22840_5_gram6_run64_eq : (box22840_5_gram6_run32.bind (run row22840Orientation.signs 32 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a2716541)) = box22840_5_gram6_run64 := by decide +kernel

private def box22840_5_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22840_5_gram6_run64.bind (run row22840Orientation.signs 2 0x86b58573))).map Grid.toRows)
private def box22840_5_gram6_run96 : Option (Grid 12) := box22840_5_gram6_run96Rows.map Grid.ofRows
private theorem box22840_5_gram6_run96_eq : (box22840_5_gram6_run64.bind (run row22840Orientation.signs 2 0x86b58573)) = box22840_5_gram6_run96 := by decide +kernel

private theorem box22840_5_gram6_run : box22840_5_gram4_right.bind (run row22840Orientation.signs 98 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a681857173212130321061a9b7958173217387a186a195a1a571732121303210a69773948173217387a14371543176902130321061a9a194719421734391903121303210) = box22840_5_gram6_run96 :=
  run_from_eq row22840Orientation.signs 32 66 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a681857173212130321061a9b7958173217387a186a195a1a571732121303210a69773948173217387a14371543176902130321061a9a194719421734391903121303210 box22840_5_gram6_run0_eq (run_from_eq row22840Orientation.signs 32 34 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a6818571 box22840_5_gram6_run32_eq (run_from_eq row22840Orientation.signs 32 2 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a2716541 box22840_5_gram6_run64_eq (box22840_5_gram6_run96_eq)))

def box22840_5_gram6 : Tree 12 := .close 98 0x86b58573753287a186a1a68186715371654173212130321061a965b861b885b786b5b1a5857381732173b762753287a186a1b2a1ba81b781a681a57154715371a271654173212130321076a961a965b8b1a58573a27381732173753287a186a1ba81a681a5715471a37173212130321061a9b185857381732173753287a186a1a681857173212130321061a9b7958173217387a186a195a1a571732121303210a69773948173217387a14371543176902130321061a9a194719421734391903121303210
private theorem box22840_5_gram6_checked : box22840_5_gram6.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22840_5_gram6_run (by decide +kernel)

def box22840_5_gram4 : Tree 12 := .split 39 0x217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210217370312130321071942173614221303210 1 9 (191447415320334) box22840_5_gram5 box22840_5_gram6
private theorem box22840_5_gram4_checked : box22840_5_gram4.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box22840_5_gram4_run box22840_5_gram4_left_eq box22840_5_gram4_right_eq box22840_5_gram5_checked box22840_5_gram6_checked

def box22840_5_gram2 : Tree 12 := .split 20 0x21732130321021732130321021732130321021733210217321303210217321303210217321303210 1 9 (173934844805096) box22840_5_gram3 box22840_5_gram4
private theorem box22840_5_gram2_checked : box22840_5_gram2.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22840_5_gram2_run box22840_5_gram2_left_eq box22840_5_gram2_right_eq box22840_5_gram3_checked box22840_5_gram4_checked

def box22840_5_gram0 : Tree 12 := .split 44 0x21739143432121303210217321303210217321303210217321303210217321303210217321303210217321303210217321303210215321303210215321303210a184215332402130321043a9a69421534371a53132702130 1 9 (138909703774619) box22840_5_gram1 box22840_5_gram2
private theorem box22840_5_gram0_checked : box22840_5_gram0.checkToFrom row22840Orientation.signs (fun _ => false) box22840_5_start = true :=
  Tree.checkToFrom_split_eq box22840_5_gram0_run box22840_5_gram0_left_eq box22840_5_gram0_right_eq box22840_5_gram1_checked box22840_5_gram2_checked

def box22840_5 : CoherenceTree 12 := .box box22840_5_gram0

theorem box22840_5_checked : box22840_5.withAngles row22840Pattern row22840Orientation.signs row22840Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22840Pattern) (s := row22840Orientation.signs) (cuts := row22840Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22840_5_gram0)
    box22840_5_start_eq box22840_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
