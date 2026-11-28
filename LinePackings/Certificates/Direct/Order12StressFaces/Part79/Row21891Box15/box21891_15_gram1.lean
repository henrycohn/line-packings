module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box15.Bounds

/-! # Gram checks for row 21891 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram0_left.bind (run row21891Orientation.signs 19 0x21303210215321303210215321303210215321303210b6a92153a960213032102153a0422130))).map Grid.toRows)
private def box21891_15_gram1_run0 : Option (Grid 12) := box21891_15_gram1_run0Rows.map Grid.ofRows
private theorem box21891_15_gram1_run0_eq : (box21891_15_gram0_left.bind (run row21891Orientation.signs 19 0x21303210215321303210215321303210215321303210b6a92153a960213032102153a0422130)) = box21891_15_gram1_run0 := by decide +kernel

private theorem box21891_15_gram1_run : box21891_15_gram0_left.bind (run row21891Orientation.signs 19 0x21303210215321303210215321303210215321303210b6a92153a960213032102153a0422130) = box21891_15_gram1_run0 :=
  box21891_15_gram1_run0_eq

private def box21891_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram1_run0 0 0 1 2 (88626795755490) false).map Grid.toRows)
private def box21891_15_gram1_left : Option (Grid 12) := box21891_15_gram1_leftRows.map Grid.ofRows
private theorem box21891_15_gram1_left_eq : splitChild? row21891Orientation.signs box21891_15_gram1_run0 0 0 1 2 (88626795755490) false = box21891_15_gram1_left := by decide +kernel

private def box21891_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram1_run0 0 0 1 2 (88626795755490) true).map Grid.toRows)
private def box21891_15_gram1_right : Option (Grid 12) := box21891_15_gram1_rightRows.map Grid.ofRows
private theorem box21891_15_gram1_right_eq : splitChild? row21891Orientation.signs box21891_15_gram1_run0 0 0 1 2 (88626795755490) true = box21891_15_gram1_right := by decide +kernel

private def box21891_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram1_left.bind (run row21891Orientation.signs 9 0xa051a1422153532150213210215353213210))).map Grid.toRows)
private def box21891_15_gram2_run0 : Option (Grid 12) := box21891_15_gram2_run0Rows.map Grid.ofRows
private theorem box21891_15_gram2_run0_eq : (box21891_15_gram1_left.bind (run row21891Orientation.signs 9 0xa051a1422153532150213210215353213210)) = box21891_15_gram2_run0 := by decide +kernel

private theorem box21891_15_gram2_run : box21891_15_gram1_left.bind (run row21891Orientation.signs 9 0xa051a1422153532150213210215353213210) = box21891_15_gram2_run0 :=
  box21891_15_gram2_run0_eq

private def box21891_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram2_run0 0 0 2 4 (-127768698311744) false).map Grid.toRows)
private def box21891_15_gram2_left : Option (Grid 12) := box21891_15_gram2_leftRows.map Grid.ofRows
private theorem box21891_15_gram2_left_eq : splitChild? row21891Orientation.signs box21891_15_gram2_run0 0 0 2 4 (-127768698311744) false = box21891_15_gram2_left := by decide +kernel

private def box21891_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram2_run0 0 0 2 4 (-127768698311744) true).map Grid.toRows)
private def box21891_15_gram2_right : Option (Grid 12) := box21891_15_gram2_rightRows.map Grid.ofRows
private theorem box21891_15_gram2_right_eq : splitChild? row21891Orientation.signs box21891_15_gram2_run0 0 0 2 4 (-127768698311744) true = box21891_15_gram2_right := by decide +kernel

private def box21891_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042))).map Grid.toRows)
private def box21891_15_gram3_run0 : Option (Grid 12) := box21891_15_gram3_run0Rows.map Grid.ofRows
private theorem box21891_15_gram3_run0_eq : (box21891_15_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042)) = box21891_15_gram3_run0 := by decide +kernel

private theorem box21891_15_gram3_run : box21891_15_gram2_left.bind (run row21891Orientation.signs 3 0xa510a142a042) = box21891_15_gram3_run0 :=
  box21891_15_gram3_run0_eq

def box21891_15_gram3 : Tree 12 := .close 3 0xa510a142a042
private theorem box21891_15_gram3_checked : box21891_15_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram3_run (by decide +kernel)

private def box21891_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram2_right.bind (run row21891Orientation.signs 3 0x76427042a240))).map Grid.toRows)
private def box21891_15_gram4_run0 : Option (Grid 12) := box21891_15_gram4_run0Rows.map Grid.ofRows
private theorem box21891_15_gram4_run0_eq : (box21891_15_gram2_right.bind (run row21891Orientation.signs 3 0x76427042a240)) = box21891_15_gram4_run0 := by decide +kernel

private theorem box21891_15_gram4_run : box21891_15_gram2_right.bind (run row21891Orientation.signs 3 0x76427042a240) = box21891_15_gram4_run0 :=
  box21891_15_gram4_run0_eq

private def box21891_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram4_run0 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21891_15_gram4_left : Option (Grid 12) := box21891_15_gram4_leftRows.map Grid.ofRows
private theorem box21891_15_gram4_left_eq : splitChild? row21891Orientation.signs box21891_15_gram4_run0 0 0 1 2 (73438564056865) false = box21891_15_gram4_left := by decide +kernel

private def box21891_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram4_run0 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21891_15_gram4_right : Option (Grid 12) := box21891_15_gram4_rightRows.map Grid.ofRows
private theorem box21891_15_gram4_right_eq : splitChild? row21891Orientation.signs box21891_15_gram4_run0 0 0 1 2 (73438564056865) true = box21891_15_gram4_right := by decide +kernel

private def box21891_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram4_left.bind (run row21891Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21891_15_gram5_run0 : Option (Grid 12) := box21891_15_gram5_run0Rows.map Grid.ofRows
private theorem box21891_15_gram5_run0_eq : (box21891_15_gram4_left.bind (run row21891Orientation.signs 2 0x10323251)) = box21891_15_gram5_run0 := by decide +kernel

private theorem box21891_15_gram5_run : box21891_15_gram4_left.bind (run row21891Orientation.signs 2 0x10323251) = box21891_15_gram5_run0 :=
  box21891_15_gram5_run0_eq

def box21891_15_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21891_15_gram5_checked : box21891_15_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram5_run (by decide +kernel)

private def box21891_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram4_right.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a73280328271a3217021b6a9b2a671a4a674a253a732a321a960b6a9a674a253a732a051a321a960a674a2536072a342a142a73275327032a3217321532143213210))).map Grid.toRows)
private def box21891_15_gram6_run0 : Option (Grid 12) := box21891_15_gram6_run0Rows.map Grid.ofRows
private theorem box21891_15_gram6_run0_eq : (box21891_15_gram4_right.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a73280328271a3217021b6a9b2a671a4a674a253a732a321a960b6a9a674a253a732a051a321a960a674a2536072a342a142a73275327032a3217321532143213210)) = box21891_15_gram6_run0 := by decide +kernel

private def box21891_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram6_run0.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a732))).map Grid.toRows)
private def box21891_15_gram6_run32 : Option (Grid 12) := box21891_15_gram6_run32Rows.map Grid.ofRows
private theorem box21891_15_gram6_run32_eq : (box21891_15_gram6_run0.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a732)) = box21891_15_gram6_run32 := by decide +kernel

private def box21891_15_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram6_run32.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086ba))).map Grid.toRows)
private def box21891_15_gram6_run64 : Option (Grid 12) := box21891_15_gram6_run64Rows.map Grid.ofRows
private theorem box21891_15_gram6_run64_eq : (box21891_15_gram6_run32.bind (run row21891Orientation.signs 32 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086ba)) = box21891_15_gram6_run64 := by decide +kernel

private def box21891_15_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram6_run64.bind (run row21891Orientation.signs 20 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586))).map Grid.toRows)
private def box21891_15_gram6_run96 : Option (Grid 12) := box21891_15_gram6_run96Rows.map Grid.ofRows
private theorem box21891_15_gram6_run96_eq : (box21891_15_gram6_run64.bind (run row21891Orientation.signs 20 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586)) = box21891_15_gram6_run96 := by decide +kernel

private theorem box21891_15_gram6_run : box21891_15_gram4_right.bind (run row21891Orientation.signs 116 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a73280328271a3217021b6a9b2a671a4a674a253a732a321a960b6a9a674a253a732a051a321a960a674a2536072a342a142a73275327032a3217321532143213210) = box21891_15_gram6_run96 :=
  run_from_eq row21891Orientation.signs 32 84 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a73280328271a3217021b6a9b2a671a4a674a253a732a321a960b6a9a674a253a732a051a321a960a674a2536072a342a142a73275327032a3217321532143213210 box21891_15_gram6_run0_eq (run_from_eq row21891Orientation.signs 32 52 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a732 box21891_15_gram6_run32_eq (run_from_eq row21891Orientation.signs 32 20 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086ba box21891_15_gram6_run64_eq (box21891_15_gram6_run96_eq)))

private def box21891_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram6_run96 0 0 2 4 (-116782889266764) false).map Grid.toRows)
private def box21891_15_gram6_left : Option (Grid 12) := box21891_15_gram6_leftRows.map Grid.ofRows
private theorem box21891_15_gram6_left_eq : splitChild? row21891Orientation.signs box21891_15_gram6_run96 0 0 2 4 (-116782889266764) false = box21891_15_gram6_left := by decide +kernel

private def box21891_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_15_gram6_run96 0 0 2 4 (-116782889266764) true).map Grid.toRows)
private def box21891_15_gram6_right : Option (Grid 12) := box21891_15_gram6_rightRows.map Grid.ofRows
private theorem box21891_15_gram6_right_eq : splitChild? row21891Orientation.signs box21891_15_gram6_run96 0 0 2 4 (-116782889266764) true = box21891_15_gram6_right := by decide +kernel

private def box21891_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram6_left.bind (run row21891Orientation.signs 7 0x85767685867585a365727642a342))).map Grid.toRows)
private def box21891_15_gram7_run0 : Option (Grid 12) := box21891_15_gram7_run0Rows.map Grid.ofRows
private theorem box21891_15_gram7_run0_eq : (box21891_15_gram6_left.bind (run row21891Orientation.signs 7 0x85767685867585a365727642a342)) = box21891_15_gram7_run0 := by decide +kernel

private theorem box21891_15_gram7_run : box21891_15_gram6_left.bind (run row21891Orientation.signs 7 0x85767685867585a365727642a342) = box21891_15_gram7_run0 :=
  box21891_15_gram7_run0_eq

def box21891_15_gram7 : Tree 12 := .close 7 0x85767685867585a365727642a342
private theorem box21891_15_gram7_checked : box21891_15_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_15_gram7_run (by decide +kernel)

private def box21891_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram6_right.bind (run row21891Orientation.signs 21 0x30a8a8b6a0b680a6a396b0868675b674a67485a363726072b76276427042b781a9b0b4a0b690a860b460))).map Grid.toRows)
private def box21891_15_gram8_run0 : Option (Grid 12) := box21891_15_gram8_run0Rows.map Grid.ofRows
private theorem box21891_15_gram8_run0_eq : (box21891_15_gram6_right.bind (run row21891Orientation.signs 21 0x30a8a8b6a0b680a6a396b0868675b674a67485a363726072b76276427042b781a9b0b4a0b690a860b460)) = box21891_15_gram8_run0 := by decide +kernel

private theorem box21891_15_gram8_run : box21891_15_gram6_right.bind (run row21891Orientation.signs 21 0x30a8a8b6a0b680a6a396b0868675b674a67485a363726072b76276427042b781a9b0b4a0b690a860b460) = box21891_15_gram8_run0 :=
  box21891_15_gram8_run0_eq

def box21891_15_gram8 : Tree 12 := .close 21 0x30a8a8b6a0b680a6a396b0868675b674a67485a363726072b76276427042b781a9b0b4a0b690a860b460
private theorem box21891_15_gram8_checked : box21891_15_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram8_run (by decide +kernel)

def box21891_15_gram6 : Tree 12 := .split 116 0x86ba65a8a8b6a0b6b0a680a6b086867585a3b1a2b2a0b690a86086ba85baa8b6b5a6b2a6b0a6b586b186b086b690a86086ba85baa8b6b5a6b0a6b586b086b690b0a6b086a821b69086bab0a6b08682714031a8217021b69086bab1a6b0a6b08686718571b69086bab0a671a4a674b083b3a243a261a2867261726072a73282717021b690b2a6b0a671a4b083a25365a2b3a2a821a321b690b2a6b0a6a674b083a253b3a26072a73280328271a3217021b6a9b2a671a4a674a253a732a321a960b6a9a674a253a732a051a321a960a674a2536072a342a142a73275327032a3217321532143213210 2 4 (-116782889266764) box21891_15_gram7 box21891_15_gram8
private theorem box21891_15_gram6_checked : box21891_15_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram6_run box21891_15_gram6_left_eq box21891_15_gram6_right_eq box21891_15_gram7_checked box21891_15_gram8_checked

def box21891_15_gram4 : Tree 12 := .split 3 0x76427042a240 1 2 (73438564056865) box21891_15_gram5 box21891_15_gram6
private theorem box21891_15_gram4_checked : box21891_15_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box21891_15_gram4_run box21891_15_gram4_left_eq box21891_15_gram4_right_eq box21891_15_gram5_checked box21891_15_gram6_checked

def box21891_15_gram2 : Tree 12 := .split 9 0xa051a1422153532150213210215353213210 2 4 (-127768698311744) box21891_15_gram3 box21891_15_gram4
private theorem box21891_15_gram2_checked : box21891_15_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram2_run box21891_15_gram2_left_eq box21891_15_gram2_right_eq box21891_15_gram3_checked box21891_15_gram4_checked

private def box21891_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram1_right.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a2437260727642a0427042a73281328032703254a153718271a251a051a34182314231403173214321502121303210b2a6b2834372a1428132713282718231423121303210))).map Grid.toRows)
private def box21891_15_gram9_run0 : Option (Grid 12) := box21891_15_gram9_run0Rows.map Grid.ofRows
private theorem box21891_15_gram9_run0_eq : (box21891_15_gram1_right.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a2437260727642a0427042a73281328032703254a153718271a251a051a34182314231403173214321502121303210b2a6b2834372a1428132713282718231423121303210)) = box21891_15_gram9_run0 := by decide +kernel

private def box21891_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram9_run0.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a243726072))).map Grid.toRows)
private def box21891_15_gram9_run32 : Option (Grid 12) := box21891_15_gram9_run32Rows.map Grid.ofRows
private theorem box21891_15_gram9_run32_eq : (box21891_15_gram9_run0.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a243726072)) = box21891_15_gram9_run32 := by decide +kernel

private def box21891_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram9_run32.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a253))).map Grid.toRows)
private def box21891_15_gram9_run64 : Option (Grid 12) := box21891_15_gram9_run64Rows.map Grid.ofRows
private theorem box21891_15_gram9_run64_eq : (box21891_15_gram9_run32.bind (run row21891Orientation.signs 32 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a253)) = box21891_15_gram9_run64 := by decide +kernel

private def box21891_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_15_gram9_run64.bind (run row21891Orientation.signs 7 0x1096918461848693849361939183))).map Grid.toRows)
private def box21891_15_gram9_run96 : Option (Grid 12) := box21891_15_gram9_run96Rows.map Grid.ofRows
private theorem box21891_15_gram9_run96_eq : (box21891_15_gram9_run64.bind (run row21891Orientation.signs 7 0x1096918461848693849361939183)) = box21891_15_gram9_run96 := by decide +kernel

private theorem box21891_15_gram9_run : box21891_15_gram1_right.bind (run row21891Orientation.signs 103 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a2437260727642a0427042a73281328032703254a153718271a251a051a34182314231403173214321502121303210b2a6b2834372a1428132713282718231423121303210) = box21891_15_gram9_run96 :=
  run_from_eq row21891Orientation.signs 32 71 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a2437260727642a0427042a73281328032703254a153718271a251a051a34182314231403173214321502121303210b2a6b2834372a1428132713282718231423121303210 box21891_15_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 39 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a243726072 box21891_15_gram9_run32_eq (run_from_eq row21891Orientation.signs 32 7 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a253 box21891_15_gram9_run64_eq (box21891_15_gram9_run96_eq)))

def box21891_15_gram9 : Tree 12 := .close 103 0x1096918461848693849361939183908380a26372437260727642704298719761a0518231423140319721432150219460321098ba92bab2a8a8b6b2a6847573a471a421a470a4a67461749163a25343a286726372607276426142a7327532813253718271a341823142314031a82173214321b690a96021303210b0a671a461a470a4a674b083a253b3a2437260727642a0427042a73281328032703254a153718271a251a051a34182314231403173214321502121303210b2a6b2834372a1428132713282718231423121303210
private theorem box21891_15_gram9_checked : box21891_15_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box21891_15_gram9_run (by decide +kernel)

def box21891_15_gram1 : Tree 12 := .split 19 0x21303210215321303210215321303210215321303210b6a92153a960213032102153a0422130 1 2 (88626795755490) box21891_15_gram2 box21891_15_gram9
theorem box21891_15_gram1_checked : box21891_15_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_15_gram1_run box21891_15_gram1_left_eq box21891_15_gram1_right_eq box21891_15_gram2_checked box21891_15_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
