module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box22714_2_start : Option (Grid 12) := box22714_2_startRows.map Grid.ofRows
private theorem box22714_2_start_eq : (some (angleStart row22714Pattern row22714Cuts (206743370393976, 207482242207841))) = box22714_2_start := by decide +kernel

private def box22714_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_start.bind (run row22714Orientation.signs 1 0x7382))).map Grid.toRows)
private def box22714_2_gram0_run0 : Option (Grid 12) := box22714_2_gram0_run0Rows.map Grid.ofRows
private theorem box22714_2_gram0_run0_eq : (box22714_2_start.bind (run row22714Orientation.signs 1 0x7382)) = box22714_2_gram0_run0 := by decide +kernel

private theorem box22714_2_gram0_run : box22714_2_start.bind (run row22714Orientation.signs 1 0x7382) = box22714_2_gram0_run0 :=
  box22714_2_gram0_run0_eq

private def box22714_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram0_run0 0 0 1 2 (84597177742624) false).map Grid.toRows)
private def box22714_2_gram0_left : Option (Grid 12) := box22714_2_gram0_leftRows.map Grid.ofRows
private theorem box22714_2_gram0_left_eq : splitChild? row22714Orientation.signs box22714_2_gram0_run0 0 0 1 2 (84597177742624) false = box22714_2_gram0_left := by decide +kernel

private def box22714_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram0_run0 0 0 1 2 (84597177742624) true).map Grid.toRows)
private def box22714_2_gram0_right : Option (Grid 12) := box22714_2_gram0_rightRows.map Grid.ofRows
private theorem box22714_2_gram0_right_eq : splitChild? row22714Orientation.signs box22714_2_gram0_run0 0 0 1 2 (84597177742624) true = box22714_2_gram0_right := by decide +kernel

private def box22714_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram0_left.bind (run row22714Orientation.signs 25 0xa13281328261a382a83281328261a321a132813282613210a3826052813282615021216032106052a82150212160a3956120))).map Grid.toRows)
private def box22714_2_gram1_run0 : Option (Grid 12) := box22714_2_gram1_run0Rows.map Grid.ofRows
private theorem box22714_2_gram1_run0_eq : (box22714_2_gram0_left.bind (run row22714Orientation.signs 25 0xa13281328261a382a83281328261a321a132813282613210a3826052813282615021216032106052a82150212160a3956120)) = box22714_2_gram1_run0 := by decide +kernel

private theorem box22714_2_gram1_run : box22714_2_gram0_left.bind (run row22714Orientation.signs 25 0xa13281328261a382a83281328261a321a132813282613210a3826052813282615021216032106052a82150212160a3956120) = box22714_2_gram1_run0 :=
  box22714_2_gram1_run0_eq

private def box22714_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram1_run0 0 0 1 2 (69718564576199) false).map Grid.toRows)
private def box22714_2_gram1_left : Option (Grid 12) := box22714_2_gram1_leftRows.map Grid.ofRows
private theorem box22714_2_gram1_left_eq : splitChild? row22714Orientation.signs box22714_2_gram1_run0 0 0 1 2 (69718564576199) false = box22714_2_gram1_left := by decide +kernel

private def box22714_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram1_run0 0 0 1 2 (69718564576199) true).map Grid.toRows)
private def box22714_2_gram1_right : Option (Grid 12) := box22714_2_gram1_rightRows.map Grid.ofRows
private theorem box22714_2_gram1_right_eq : splitChild? row22714Orientation.signs box22714_2_gram1_run0 0 0 1 2 (69718564576199) true = box22714_2_gram1_right := by decide +kernel

private def box22714_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram1_left.bind (run row22714Orientation.signs 18 0x87baa7b8a8b7a765a8327532876182613251a6418721a6217621a3217321216061203210))).map Grid.toRows)
private def box22714_2_gram2_run0 : Option (Grid 12) := box22714_2_gram2_run0Rows.map Grid.ofRows
private theorem box22714_2_gram2_run0_eq : (box22714_2_gram1_left.bind (run row22714Orientation.signs 18 0x87baa7b8a8b7a765a8327532876182613251a6418721a6217621a3217321216061203210)) = box22714_2_gram2_run0 := by decide +kernel

private theorem box22714_2_gram2_run : box22714_2_gram1_left.bind (run row22714Orientation.signs 18 0x87baa7b8a8b7a765a8327532876182613251a6418721a6217621a3217321216061203210) = box22714_2_gram2_run0 :=
  box22714_2_gram2_run0_eq

def box22714_2_gram2 : Tree 12 := .close 18 0x87baa7b8a8b7a765a8327532876182613251a6418721a6217621a3217321216061203210
private theorem box22714_2_gram2_checked : box22714_2_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_2_gram2_run (by decide +kernel)

private def box22714_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram1_right.bind (run row22714Orientation.signs 32 0xb2a3b273a253b3a2b382a382738287baa7b8a8b7b273a253b382a382a832a732876182617621a3217321b28771a4a382a1826152a73281328761826187217621a32173213210))).map Grid.toRows)
private def box22714_2_gram3_run0 : Option (Grid 12) := box22714_2_gram3_run0Rows.map Grid.ofRows
private theorem box22714_2_gram3_run0_eq : (box22714_2_gram1_right.bind (run row22714Orientation.signs 32 0xb2a3b273a253b3a2b382a382738287baa7b8a8b7b273a253b382a382a832a732876182617621a3217321b28771a4a382a1826152a73281328761826187217621a32173213210)) = box22714_2_gram3_run0 := by decide +kernel

private def box22714_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram3_run0.bind (run row22714Orientation.signs 3 0xb2a3b273a253))).map Grid.toRows)
private def box22714_2_gram3_run32 : Option (Grid 12) := box22714_2_gram3_run32Rows.map Grid.ofRows
private theorem box22714_2_gram3_run32_eq : (box22714_2_gram3_run0.bind (run row22714Orientation.signs 3 0xb2a3b273a253)) = box22714_2_gram3_run32 := by decide +kernel

private theorem box22714_2_gram3_run : box22714_2_gram1_right.bind (run row22714Orientation.signs 35 0xb2a3b273a253b3a2b382a382738287baa7b8a8b7b273a253b382a382a832a732876182617621a3217321b28771a4a382a1826152a73281328761826187217621a32173213210) = box22714_2_gram3_run32 :=
  run_from_eq row22714Orientation.signs 32 3 0xb2a3b273a253b3a2b382a382738287baa7b8a8b7b273a253b382a382a832a732876182617621a3217321b28771a4a382a1826152a73281328761826187217621a32173213210 box22714_2_gram3_run0_eq (box22714_2_gram3_run32_eq)

def box22714_2_gram3 : Tree 12 := .close 35 0xb2a3b273a253b3a2b382a382738287baa7b8a8b7b273a253b382a382a832a732876182617621a3217321b28771a4a382a1826152a73281328761826187217621a32173213210
private theorem box22714_2_gram3_checked : box22714_2_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_2_gram3_run (by decide +kernel)

def box22714_2_gram1 : Tree 12 := .split 25 0xa13281328261a382a83281328261a321a132813282613210a3826052813282615021216032106052a82150212160a3956120 1 2 (69718564576199) box22714_2_gram2 box22714_2_gram3
private theorem box22714_2_gram1_checked : box22714_2_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_2_gram1_run box22714_2_gram1_left_eq box22714_2_gram1_right_eq box22714_2_gram2_checked box22714_2_gram3_checked

private def box22714_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram0_right.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a253a382a732a1328261a253a382a8328132826173213210a3826152a83281328261a321532121303210a382615281328261213032102130321061528132a82121303210a18221303210))).map Grid.toRows)
private def box22714_2_gram4_run0 : Option (Grid 12) := box22714_2_gram4_run0Rows.map Grid.ofRows
private theorem box22714_2_gram4_run0_eq : (box22714_2_gram0_right.bind (run row22714Orientation.signs 32 0xb28771a4a73287617621732171a4a253a382a732a1328261a253a382a8328132826173213210a3826152a83281328261a321532121303210a382615281328261213032102130321061528132a82121303210a18221303210)) = box22714_2_gram4_run0 := by decide +kernel

private def box22714_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram4_run0.bind (run row22714Orientation.signs 12 0xb28771a4a73287617621732171a4a253a382a732a1328261))).map Grid.toRows)
private def box22714_2_gram4_run32 : Option (Grid 12) := box22714_2_gram4_run32Rows.map Grid.ofRows
private theorem box22714_2_gram4_run32_eq : (box22714_2_gram4_run0.bind (run row22714Orientation.signs 12 0xb28771a4a73287617621732171a4a253a382a732a1328261)) = box22714_2_gram4_run32 := by decide +kernel

private theorem box22714_2_gram4_run : box22714_2_gram0_right.bind (run row22714Orientation.signs 44 0xb28771a4a73287617621732171a4a253a382a732a1328261a253a382a8328132826173213210a3826152a83281328261a321532121303210a382615281328261213032102130321061528132a82121303210a18221303210) = box22714_2_gram4_run32 :=
  run_from_eq row22714Orientation.signs 32 12 0xb28771a4a73287617621732171a4a253a382a732a1328261a253a382a8328132826173213210a3826152a83281328261a321532121303210a382615281328261213032102130321061528132a82121303210a18221303210 box22714_2_gram4_run0_eq (box22714_2_gram4_run32_eq)

private def box22714_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram4_run32 0 0 1 2 (94754654757337) false).map Grid.toRows)
private def box22714_2_gram4_left : Option (Grid 12) := box22714_2_gram4_leftRows.map Grid.ofRows
private theorem box22714_2_gram4_left_eq : splitChild? row22714Orientation.signs box22714_2_gram4_run32 0 0 1 2 (94754654757337) false = box22714_2_gram4_left := by decide +kernel

private def box22714_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_2_gram4_run32 0 0 1 2 (94754654757337) true).map Grid.toRows)
private def box22714_2_gram4_right : Option (Grid 12) := box22714_2_gram4_rightRows.map Grid.ofRows
private theorem box22714_2_gram4_right_eq : splitChild? row22714Orientation.signs box22714_2_gram4_run32 0 0 1 2 (94754654757337) true = box22714_2_gram4_right := by decide +kernel

private def box22714_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram4_left.bind (run row22714Orientation.signs 15 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173213210))).map Grid.toRows)
private def box22714_2_gram5_run0 : Option (Grid 12) := box22714_2_gram5_run0Rows.map Grid.ofRows
private theorem box22714_2_gram5_run0_eq : (box22714_2_gram4_left.bind (run row22714Orientation.signs 15 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173213210)) = box22714_2_gram5_run0 := by decide +kernel

private theorem box22714_2_gram5_run : box22714_2_gram4_left.bind (run row22714Orientation.signs 15 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173213210) = box22714_2_gram5_run0 :=
  box22714_2_gram5_run0_eq

def box22714_2_gram5 : Tree 12 := .close 15 0x872187baa7b8a8b771a4a832a73281328761826187217621a32173213210
private theorem box22714_2_gram5_checked : box22714_2_gram5.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box22714_2_gram5_run (by decide +kernel)

private def box22714_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram4_right.bind (run row22714Orientation.signs 32 0xa273a253a3b2b38273828261732153212130321087baa7b8b2a8a8b771a4b273a753a253b382a3826152a832a73287327532813282618721a3217321532121303210))).map Grid.toRows)
private def box22714_2_gram6_run0 : Option (Grid 12) := box22714_2_gram6_run0Rows.map Grid.ofRows
private theorem box22714_2_gram6_run0_eq : (box22714_2_gram4_right.bind (run row22714Orientation.signs 32 0xa273a253a3b2b38273828261732153212130321087baa7b8b2a8a8b771a4b273a753a253b382a3826152a832a73287327532813282618721a3217321532121303210)) = box22714_2_gram6_run0 := by decide +kernel

private def box22714_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_2_gram6_run0.bind (run row22714Orientation.signs 1 0xa273))).map Grid.toRows)
private def box22714_2_gram6_run32 : Option (Grid 12) := box22714_2_gram6_run32Rows.map Grid.ofRows
private theorem box22714_2_gram6_run32_eq : (box22714_2_gram6_run0.bind (run row22714Orientation.signs 1 0xa273)) = box22714_2_gram6_run32 := by decide +kernel

private theorem box22714_2_gram6_run : box22714_2_gram4_right.bind (run row22714Orientation.signs 33 0xa273a253a3b2b38273828261732153212130321087baa7b8b2a8a8b771a4b273a753a253b382a3826152a832a73287327532813282618721a3217321532121303210) = box22714_2_gram6_run32 :=
  run_from_eq row22714Orientation.signs 32 1 0xa273a253a3b2b38273828261732153212130321087baa7b8b2a8a8b771a4b273a753a253b382a3826152a832a73287327532813282618721a3217321532121303210 box22714_2_gram6_run0_eq (box22714_2_gram6_run32_eq)

def box22714_2_gram6 : Tree 12 := .close 33 0xa273a253a3b2b38273828261732153212130321087baa7b8b2a8a8b771a4b273a753a253b382a3826152a832a73287327532813282618721a3217321532121303210
private theorem box22714_2_gram6_checked : box22714_2_gram6.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box22714_2_gram6_run (by decide +kernel)

def box22714_2_gram4 : Tree 12 := .split 44 0xb28771a4a73287617621732171a4a253a382a732a1328261a253a382a8328132826173213210a3826152a83281328261a321532121303210a382615281328261213032102130321061528132a82121303210a18221303210 1 2 (94754654757337) box22714_2_gram5 box22714_2_gram6
private theorem box22714_2_gram4_checked : box22714_2_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box22714_2_gram4_run box22714_2_gram4_left_eq box22714_2_gram4_right_eq box22714_2_gram5_checked box22714_2_gram6_checked

def box22714_2_gram0 : Tree 12 := .split 1 0x7382 1 2 (84597177742624) box22714_2_gram1 box22714_2_gram4
private theorem box22714_2_gram0_checked : box22714_2_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_2_start = true :=
  Tree.checkToFrom_split_eq box22714_2_gram0_run box22714_2_gram0_left_eq box22714_2_gram0_right_eq box22714_2_gram1_checked box22714_2_gram4_checked

def box22714_2 : CoherenceTree 12 := .box box22714_2_gram0

theorem box22714_2_checked : box22714_2.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box22714_2_gram0)
    box22714_2_start_eq box22714_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
