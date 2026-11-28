module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box22714_3_start : Option (Grid 12) := box22714_3_startRows.map Grid.ofRows
private theorem box22714_3_start_eq : (some (angleStart row22714Pattern row22714Cuts (207482242207841, 208221114021707))) = box22714_3_start := by decide +kernel

private def box22714_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_start.bind (run row22714Orientation.signs 3 0x738221606410))).map Grid.toRows)
private def box22714_3_gram0_run0 : Option (Grid 12) := box22714_3_gram0_run0Rows.map Grid.ofRows
private theorem box22714_3_gram0_run0_eq : (box22714_3_start.bind (run row22714Orientation.signs 3 0x738221606410)) = box22714_3_gram0_run0 := by decide +kernel

private theorem box22714_3_gram0_run : box22714_3_start.bind (run row22714Orientation.signs 3 0x738221606410) = box22714_3_gram0_run0 :=
  box22714_3_gram0_run0_eq

private def box22714_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram0_run0 0 0 1 2 (86207347005319) false).map Grid.toRows)
private def box22714_3_gram0_left : Option (Grid 12) := box22714_3_gram0_leftRows.map Grid.ofRows
private theorem box22714_3_gram0_left_eq : splitChild? row22714Orientation.signs box22714_3_gram0_run0 0 0 1 2 (86207347005319) false = box22714_3_gram0_left := by decide +kernel

private def box22714_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram0_run0 0 0 1 2 (86207347005319) true).map Grid.toRows)
private def box22714_3_gram0_right : Option (Grid 12) := box22714_3_gram0_rightRows.map Grid.ofRows
private theorem box22714_3_gram0_right_eq : splitChild? row22714Orientation.signs box22714_3_gram0_run0 0 0 1 2 (86207347005319) true = box22714_3_gram0_right := by decide +kernel

private def box22714_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram0_left.bind (run row22714Orientation.signs 32 0x813282618132826181328261813282613210a395b175a1328132a3215321649021603210b287a39560528721532150212160a382a1526052a821502161203210))).map Grid.toRows)
private def box22714_3_gram1_run0 : Option (Grid 12) := box22714_3_gram1_run0Rows.map Grid.ofRows
private theorem box22714_3_gram1_run0_eq : (box22714_3_gram0_left.bind (run row22714Orientation.signs 32 0x813282618132826181328261813282613210a395b175a1328132a3215321649021603210b287a39560528721532150212160a382a1526052a821502161203210)) = box22714_3_gram1_run0 := by decide +kernel

private theorem box22714_3_gram1_run : box22714_3_gram0_left.bind (run row22714Orientation.signs 32 0x813282618132826181328261813282613210a395b175a1328132a3215321649021603210b287a39560528721532150212160a382a1526052a821502161203210) = box22714_3_gram1_run0 :=
  box22714_3_gram1_run0_eq

private def box22714_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram1_run0 0 0 1 2 (71508022302725) false).map Grid.toRows)
private def box22714_3_gram1_left : Option (Grid 12) := box22714_3_gram1_leftRows.map Grid.ofRows
private theorem box22714_3_gram1_left_eq : splitChild? row22714Orientation.signs box22714_3_gram1_run0 0 0 1 2 (71508022302725) false = box22714_3_gram1_left := by decide +kernel

private def box22714_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram1_run0 0 0 1 2 (71508022302725) true).map Grid.toRows)
private def box22714_3_gram1_right : Option (Grid 12) := box22714_3_gram1_rightRows.map Grid.ofRows
private theorem box22714_3_gram1_right_eq : splitChild? row22714Orientation.signs box22714_3_gram1_run0 0 0 1 2 (71508022302725) true = box22714_3_gram1_right := by decide +kernel

private def box22714_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram1_left.bind (run row22714Orientation.signs 32 0xb2a3b273a253b3a2b382a3827382a832b2718261a3215321216087baa7b8a8b7a765a265b1a4b4a2b182a1826052a832a732753281328761826142613251a6418721a6217621a3217321502161203210))).map Grid.toRows)
private def box22714_3_gram2_run0 : Option (Grid 12) := box22714_3_gram2_run0Rows.map Grid.ofRows
private theorem box22714_3_gram2_run0_eq : (box22714_3_gram1_left.bind (run row22714Orientation.signs 32 0xb2a3b273a253b3a2b382a3827382a832b2718261a3215321216087baa7b8a8b7a765a265b1a4b4a2b182a1826052a832a732753281328761826142613251a6418721a6217621a3217321502161203210)) = box22714_3_gram2_run0 := by decide +kernel

private def box22714_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram2_run0.bind (run row22714Orientation.signs 8 0xb2a3b273a253b3a2b382a3827382a832))).map Grid.toRows)
private def box22714_3_gram2_run32 : Option (Grid 12) := box22714_3_gram2_run32Rows.map Grid.ofRows
private theorem box22714_3_gram2_run32_eq : (box22714_3_gram2_run0.bind (run row22714Orientation.signs 8 0xb2a3b273a253b3a2b382a3827382a832)) = box22714_3_gram2_run32 := by decide +kernel

private theorem box22714_3_gram2_run : box22714_3_gram1_left.bind (run row22714Orientation.signs 40 0xb2a3b273a253b3a2b382a3827382a832b2718261a3215321216087baa7b8a8b7a765a265b1a4b4a2b182a1826052a832a732753281328761826142613251a6418721a6217621a3217321502161203210) = box22714_3_gram2_run32 :=
  run_from_eq row22714Orientation.signs 32 8 0xb2a3b273a253b3a2b382a3827382a832b2718261a3215321216087baa7b8a8b7a765a265b1a4b4a2b182a1826052a832a732753281328761826142613251a6418721a6217621a3217321502161203210 box22714_3_gram2_run0_eq (box22714_3_gram2_run32_eq)

def box22714_3_gram2 : Tree 12 := .close 40 0xb2a3b273a253b3a2b382a3827382a832b2718261a3215321216087baa7b8a8b7a765a265b1a4b4a2b182a1826052a832a732753281328761826142613251a6418721a6217621a3217321502161203210
private theorem box22714_3_gram2_checked : box22714_3_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_3_gram2_run (by decide +kernel)

private def box22714_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram1_right.bind (run row22714Orientation.signs 32 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382a182a7328132876182617621a3217321a7b8b28771a4a382a182a832a7328132876182617621a321a39571a46152a732a132813282618721a321732153213210))).map Grid.toRows)
private def box22714_3_gram3_run0 : Option (Grid 12) := box22714_3_gram3_run0Rows.map Grid.ofRows
private theorem box22714_3_gram3_run0_eq : (box22714_3_gram1_right.bind (run row22714Orientation.signs 32 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382a182a7328132876182617621a3217321a7b8b28771a4a382a182a832a7328132876182617621a321a39571a46152a732a132813282618721a321732153213210)) = box22714_3_gram3_run0 := by decide +kernel

private def box22714_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram3_run0.bind (run row22714Orientation.signs 14 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382))).map Grid.toRows)
private def box22714_3_gram3_run32 : Option (Grid 12) := box22714_3_gram3_run32Rows.map Grid.ofRows
private theorem box22714_3_gram3_run32_eq : (box22714_3_gram3_run0.bind (run row22714Orientation.signs 14 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382)) = box22714_3_gram3_run32 := by decide +kernel

private theorem box22714_3_gram3_run : box22714_3_gram1_right.bind (run row22714Orientation.signs 46 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382a182a7328132876182617621a3217321a7b8b28771a4a382a182a832a7328132876182617621a321a39571a46152a732a132813282618721a321732153213210) = box22714_3_gram3_run32 :=
  run_from_eq row22714Orientation.signs 32 14 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382a182a7328132876182617621a3217321a7b8b28771a4a382a182a832a7328132876182617621a321a39571a46152a732a132813282618721a321732153213210 box22714_3_gram3_run0_eq (box22714_3_gram3_run32_eq)

def box22714_3_gram3 : Tree 12 := .close 46 0x82b7b2a3a253b382a38282618721a321a8b771a4b273a253b382a382a182a7328132876182617621a3217321a7b8b28771a4a382a182a832a7328132876182617621a321a39571a46152a732a132813282618721a321732153213210
private theorem box22714_3_gram3_checked : box22714_3_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_3_gram3_run (by decide +kernel)

def box22714_3_gram1 : Tree 12 := .split 32 0x813282618132826181328261813282613210a395b175a1328132a3215321649021603210b287a39560528721532150212160a382a1526052a821502161203210 1 2 (71508022302725) box22714_3_gram2 box22714_3_gram3
private theorem box22714_3_gram1_checked : box22714_3_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_3_gram1_run box22714_3_gram1_left_eq box22714_3_gram1_right_eq box22714_3_gram2_checked box22714_3_gram3_checked

private def box22714_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram0_right.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a3826152a832a732a13281328261a321732121303210a382a83281328261a3826152a83281328261a32121303210a382a18261528132a82121303210a18221303210))).map Grid.toRows)
private def box22714_3_gram4_run0 : Option (Grid 12) := box22714_3_gram4_run0Rows.map Grid.ofRows
private theorem box22714_3_gram4_run0_eq : (box22714_3_gram0_right.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a3826152a832a732a13281328261a321732121303210a382a83281328261a3826152a83281328261a32121303210a382a18261528132a82121303210a18221303210)) = box22714_3_gram4_run0 := by decide +kernel

private def box22714_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram4_run0.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a382))).map Grid.toRows)
private def box22714_3_gram4_run32 : Option (Grid 12) := box22714_3_gram4_run32Rows.map Grid.ofRows
private theorem box22714_3_gram4_run32_eq : (box22714_3_gram4_run0.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a382)) = box22714_3_gram4_run32 := by decide +kernel

private def box22714_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram4_run32.bind (run row22714Orientation.signs 21 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152))).map Grid.toRows)
private def box22714_3_gram4_run64 : Option (Grid 12) := box22714_3_gram4_run64Rows.map Grid.ofRows
private theorem box22714_3_gram4_run64_eq : (box22714_3_gram4_run32.bind (run row22714Orientation.signs 21 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152)) = box22714_3_gram4_run64 := by decide +kernel

private theorem box22714_3_gram4_run : box22714_3_gram0_right.bind (run row22714Orientation.signs 85 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a3826152a832a732a13281328261a321732121303210a382a83281328261a3826152a83281328261a32121303210a382a18261528132a82121303210a18221303210) = box22714_3_gram4_run64 :=
  run_from_eq row22714Orientation.signs 32 53 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a3826152a832a732a13281328261a321732121303210a382a83281328261a3826152a83281328261a32121303210a382a18261528132a82121303210a18221303210 box22714_3_gram4_run0_eq (run_from_eq row22714Orientation.signs 32 21 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a382 box22714_3_gram4_run32_eq (box22714_3_gram4_run64_eq))

private def box22714_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram4_run64 0 0 1 2 (96275152119524) false).map Grid.toRows)
private def box22714_3_gram4_left : Option (Grid 12) := box22714_3_gram4_leftRows.map Grid.ofRows
private theorem box22714_3_gram4_left_eq : splitChild? row22714Orientation.signs box22714_3_gram4_run64 0 0 1 2 (96275152119524) false = box22714_3_gram4_left := by decide +kernel

private def box22714_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_3_gram4_run64 0 0 1 2 (96275152119524) true).map Grid.toRows)
private def box22714_3_gram4_right : Option (Grid 12) := box22714_3_gram4_rightRows.map Grid.ofRows
private theorem box22714_3_gram4_right_eq : splitChild? row22714Orientation.signs box22714_3_gram4_run64 0 0 1 2 (96275152119524) true = box22714_3_gram4_right := by decide +kernel

private def box22714_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram4_left.bind (run row22714Orientation.signs 26 0x82b7b2a3a253b382a382a832876182617621a8b771a4b273a253b382a3826152a832a7328732813282618721a321732153213210))).map Grid.toRows)
private def box22714_3_gram5_run0 : Option (Grid 12) := box22714_3_gram5_run0Rows.map Grid.ofRows
private theorem box22714_3_gram5_run0_eq : (box22714_3_gram4_left.bind (run row22714Orientation.signs 26 0x82b7b2a3a253b382a382a832876182617621a8b771a4b273a253b382a3826152a832a7328732813282618721a321732153213210)) = box22714_3_gram5_run0 := by decide +kernel

private theorem box22714_3_gram5_run : box22714_3_gram4_left.bind (run row22714Orientation.signs 26 0x82b7b2a3a253b382a382a832876182617621a8b771a4b273a253b382a3826152a832a7328732813282618721a321732153213210) = box22714_3_gram5_run0 :=
  box22714_3_gram5_run0_eq

def box22714_3_gram5 : Tree 12 := .close 26 0x82b7b2a3a253b382a382a832876182617621a8b771a4b273a253b382a3826152a832a7328732813282618721a321732153213210
private theorem box22714_3_gram5_checked : box22714_3_gram5.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box22714_3_gram5_run (by decide +kernel)

private def box22714_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_3_gram4_right.bind (run row22714Orientation.signs 30 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173212130321071a4a753a253a3826152a732753281328261a3217321532121303210))).map Grid.toRows)
private def box22714_3_gram6_run0 : Option (Grid 12) := box22714_3_gram6_run0Rows.map Grid.ofRows
private theorem box22714_3_gram6_run0_eq : (box22714_3_gram4_right.bind (run row22714Orientation.signs 30 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173212130321071a4a753a253a3826152a732753281328261a3217321532121303210)) = box22714_3_gram6_run0 := by decide +kernel

private theorem box22714_3_gram6_run : box22714_3_gram4_right.bind (run row22714Orientation.signs 30 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173212130321071a4a753a253a3826152a732753281328261a3217321532121303210) = box22714_3_gram6_run0 :=
  box22714_3_gram6_run0_eq

def box22714_3_gram6 : Tree 12 := .close 30 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173212130321071a4a753a253a3826152a732753281328261a3217321532121303210
private theorem box22714_3_gram6_checked : box22714_3_gram6.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box22714_3_gram6_run (by decide +kernel)

def box22714_3_gram4 : Tree 12 := .split 85 0xb28771a4a73287617621732171a4a382a832a7328261732171a4a732a13281327321321071a4a3826152a732a1328261872173212130321071a4a3826152a832a732a13281328261a32173212130321071a4a3826152a832a732a1328132826173212130321071a4a3826152a832a732a13281328261a321732121303210a382a83281328261a3826152a83281328261a32121303210a382a18261528132a82121303210a18221303210 1 2 (96275152119524) box22714_3_gram5 box22714_3_gram6
private theorem box22714_3_gram4_checked : box22714_3_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22714_3_gram4_run box22714_3_gram4_left_eq box22714_3_gram4_right_eq box22714_3_gram5_checked box22714_3_gram6_checked

def box22714_3_gram0 : Tree 12 := .split 3 0x738221606410 1 2 (86207347005319) box22714_3_gram1 box22714_3_gram4
private theorem box22714_3_gram0_checked : box22714_3_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_3_start = true :=
  Tree.checkToFrom_split_eq box22714_3_gram0_run box22714_3_gram0_left_eq box22714_3_gram0_right_eq box22714_3_gram1_checked box22714_3_gram4_checked

def box22714_3 : CoherenceTree 12 := .box box22714_3_gram0

theorem box22714_3_checked : box22714_3.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box22714_3_gram0)
    box22714_3_start_eq box22714_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
