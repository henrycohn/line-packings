module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box22714_0_start : Option (Grid 12) := box22714_0_startRows.map Grid.ofRows
private theorem box22714_0_start_eq : (some (angleStart row22714Pattern row22714Cuts (203787883138514, 205265626766245))) = box22714_0_start := by decide +kernel

private def box22714_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_start.bind (run row22714Orientation.signs 7 0x2130321021303210a39573512160))).map Grid.toRows)
private def box22714_0_gram0_run0 : Option (Grid 12) := box22714_0_gram0_run0Rows.map Grid.ofRows
private theorem box22714_0_gram0_run0_eq : (box22714_0_start.bind (run row22714Orientation.signs 7 0x2130321021303210a39573512160)) = box22714_0_gram0_run0 := by decide +kernel

private theorem box22714_0_gram0_run : box22714_0_start.bind (run row22714Orientation.signs 7 0x2130321021303210a39573512160) = box22714_0_gram0_run0 :=
  box22714_0_gram0_run0_eq

private def box22714_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_0_gram0_run0 0 0 1 2 (79910344607975) false).map Grid.toRows)
private def box22714_0_gram0_left : Option (Grid 12) := box22714_0_gram0_leftRows.map Grid.ofRows
private theorem box22714_0_gram0_left_eq : splitChild? row22714Orientation.signs box22714_0_gram0_run0 0 0 1 2 (79910344607975) false = box22714_0_gram0_left := by decide +kernel

private def box22714_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_0_gram0_run0 0 0 1 2 (79910344607975) true).map Grid.toRows)
private def box22714_0_gram0_right : Option (Grid 12) := box22714_0_gram0_rightRows.map Grid.ofRows
private theorem box22714_0_gram0_right_eq : splitChild? row22714Orientation.signs box22714_0_gram0_run0 0 0 1 2 (79910344607975) true = box22714_0_gram0_right := by decide +kernel

private def box22714_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram0_left.bind (run row22714Orientation.signs 32 0x87baa7b8b28781328761826187baa7b8a765a382a832a132813287618261a621a32187baa7b8a765a382a832a132813287618261a621a382a13281328261a3213210a3828132a8217621649021607382a18260528721502161203210))).map Grid.toRows)
private def box22714_0_gram1_run0 : Option (Grid 12) := box22714_0_gram1_run0Rows.map Grid.ofRows
private theorem box22714_0_gram1_run0_eq : (box22714_0_gram0_left.bind (run row22714Orientation.signs 32 0x87baa7b8b28781328761826187baa7b8a765a382a832a132813287618261a621a32187baa7b8a765a382a832a132813287618261a621a382a13281328261a3213210a3828132a8217621649021607382a18260528721502161203210)) = box22714_0_gram1_run0 := by decide +kernel

private def box22714_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram1_run0.bind (run row22714Orientation.signs 14 0x87baa7b8b28781328761826187baa7b8a765a382a832a13281328761))).map Grid.toRows)
private def box22714_0_gram1_run32 : Option (Grid 12) := box22714_0_gram1_run32Rows.map Grid.ofRows
private theorem box22714_0_gram1_run32_eq : (box22714_0_gram1_run0.bind (run row22714Orientation.signs 14 0x87baa7b8b28781328761826187baa7b8a765a382a832a13281328761)) = box22714_0_gram1_run32 := by decide +kernel

private theorem box22714_0_gram1_run : box22714_0_gram0_left.bind (run row22714Orientation.signs 46 0x87baa7b8b28781328761826187baa7b8a765a382a832a132813287618261a621a32187baa7b8a765a382a832a132813287618261a621a382a13281328261a3213210a3828132a8217621649021607382a18260528721502161203210) = box22714_0_gram1_run32 :=
  run_from_eq row22714Orientation.signs 32 14 0x87baa7b8b28781328761826187baa7b8a765a382a832a132813287618261a621a32187baa7b8a765a382a832a132813287618261a621a382a13281328261a3213210a3828132a8217621649021607382a18260528721502161203210 box22714_0_gram1_run0_eq (box22714_0_gram1_run32_eq)

private def box22714_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_0_gram1_run32 0 0 1 2 (61403260244463) false).map Grid.toRows)
private def box22714_0_gram1_left : Option (Grid 12) := box22714_0_gram1_leftRows.map Grid.ofRows
private theorem box22714_0_gram1_left_eq : splitChild? row22714Orientation.signs box22714_0_gram1_run32 0 0 1 2 (61403260244463) false = box22714_0_gram1_left := by decide +kernel

private def box22714_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_0_gram1_run32 0 0 1 2 (61403260244463) true).map Grid.toRows)
private def box22714_0_gram1_right : Option (Grid 12) := box22714_0_gram1_rightRows.map Grid.ofRows
private theorem box22714_0_gram1_right_eq : splitChild? row22714Orientation.signs box22714_0_gram1_run32 0 0 1 2 (61403260244463) true = box22714_0_gram1_right := by decide +kernel

private def box22714_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram1_left.bind (run row22714Orientation.signs 14 0xb2a3b273a253b3a2b382a382a83282613251a3217321532161203210))).map Grid.toRows)
private def box22714_0_gram2_run0 : Option (Grid 12) := box22714_0_gram2_run0Rows.map Grid.ofRows
private theorem box22714_0_gram2_run0_eq : (box22714_0_gram1_left.bind (run row22714Orientation.signs 14 0xb2a3b273a253b3a2b382a382a83282613251a3217321532161203210)) = box22714_0_gram2_run0 := by decide +kernel

private theorem box22714_0_gram2_run : box22714_0_gram1_left.bind (run row22714Orientation.signs 14 0xb2a3b273a253b3a2b382a382a83282613251a3217321532161203210) = box22714_0_gram2_run0 :=
  box22714_0_gram2_run0_eq

def box22714_0_gram2 : Tree 12 := .close 14 0xb2a3b273a253b3a2b382a382a83282613251a3217321532161203210
private theorem box22714_0_gram2_checked : box22714_0_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_0_gram2_run (by decide +kernel)

private def box22714_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram1_right.bind (run row22714Orientation.signs 28 0xb2a3b273a253b3a2b382a38273828261732187baa7b8a8b77164b273a253b382a3826152a832a7328132876182617621a321732153213210))).map Grid.toRows)
private def box22714_0_gram3_run0 : Option (Grid 12) := box22714_0_gram3_run0Rows.map Grid.ofRows
private theorem box22714_0_gram3_run0_eq : (box22714_0_gram1_right.bind (run row22714Orientation.signs 28 0xb2a3b273a253b3a2b382a38273828261732187baa7b8a8b77164b273a253b382a3826152a832a7328132876182617621a321732153213210)) = box22714_0_gram3_run0 := by decide +kernel

private theorem box22714_0_gram3_run : box22714_0_gram1_right.bind (run row22714Orientation.signs 28 0xb2a3b273a253b3a2b382a38273828261732187baa7b8a8b77164b273a253b382a3826152a832a7328132876182617621a321732153213210) = box22714_0_gram3_run0 :=
  box22714_0_gram3_run0_eq

def box22714_0_gram3 : Tree 12 := .close 28 0xb2a3b273a253b3a2b382a38273828261732187baa7b8a8b77164b273a253b382a3826152a832a7328132876182617621a321732153213210
private theorem box22714_0_gram3_checked : box22714_0_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_0_gram3_run (by decide +kernel)

def box22714_0_gram1 : Tree 12 := .split 46 0x87baa7b8b28781328761826187baa7b8a765a382a832a132813287618261a621a32187baa7b8a765a382a832a132813287618261a621a382a13281328261a3213210a3828132a8217621649021607382a18260528721502161203210 1 2 (61403260244463) box22714_0_gram2 box22714_0_gram3
private theorem box22714_0_gram1_checked : box22714_0_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_0_gram1_run box22714_0_gram1_left_eq box22714_0_gram1_right_eq box22714_0_gram2_checked box22714_0_gram3_checked

private def box22714_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram0_right.bind (run row22714Orientation.signs 32 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152a832a732813287618261762173212130321087baa395a253a3826152a832a73281328261a3217321213073203210a382a182615281327051a821502121303210))).map Grid.toRows)
private def box22714_0_gram4_run0 : Option (Grid 12) := box22714_0_gram4_run0Rows.map Grid.ofRows
private theorem box22714_0_gram4_run0_eq : (box22714_0_gram0_right.bind (run row22714Orientation.signs 32 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152a832a732813287618261762173212130321087baa395a253a3826152a832a73281328261a3217321213073203210a382a182615281327051a821502121303210)) = box22714_0_gram4_run0 := by decide +kernel

private def box22714_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_0_gram4_run0.bind (run row22714Orientation.signs 20 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152))).map Grid.toRows)
private def box22714_0_gram4_run32 : Option (Grid 12) := box22714_0_gram4_run32Rows.map Grid.ofRows
private theorem box22714_0_gram4_run32_eq : (box22714_0_gram4_run0.bind (run row22714Orientation.signs 20 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152)) = box22714_0_gram4_run32 := by decide +kernel

private theorem box22714_0_gram4_run : box22714_0_gram0_right.bind (run row22714Orientation.signs 52 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152a832a732813287618261762173212130321087baa395a253a3826152a832a73281328261a3217321213073203210a382a182615281327051a821502121303210) = box22714_0_gram4_run32 :=
  run_from_eq row22714Orientation.signs 32 20 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152a832a732813287618261762173212130321087baa395a253a3826152a832a73281328261a3217321213073203210a382a182615281327051a821502121303210 box22714_0_gram4_run0_eq (box22714_0_gram4_run32_eq)

def box22714_0_gram4 : Tree 12 := .close 52 0x8761762187baa7b8a8b771a4a832a732a13281328761826176212130321087baa7b8a253a3826152a832a732813287618261762173212130321087baa395a253a3826152a832a73281328261a3217321213073203210a382a182615281327051a821502121303210
private theorem box22714_0_gram4_checked : box22714_0_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box22714_0_gram4_run (by decide +kernel)

def box22714_0_gram0 : Tree 12 := .split 7 0x2130321021303210a39573512160 1 2 (79910344607975) box22714_0_gram1 box22714_0_gram4
private theorem box22714_0_gram0_checked : box22714_0_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_0_start = true :=
  Tree.checkToFrom_split_eq box22714_0_gram0_run box22714_0_gram0_left_eq box22714_0_gram0_right_eq box22714_0_gram1_checked box22714_0_gram4_checked

def box22714_0 : CoherenceTree 12 := .box box22714_0_gram0

theorem box22714_0_checked : box22714_0.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box22714_0_gram0)
    box22714_0_start_eq box22714_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
