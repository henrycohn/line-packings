module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22714 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22714_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22714Pattern row22714Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box22714_1_start : Option (Grid 12) := box22714_1_startRows.map Grid.ofRows
private theorem box22714_1_start_eq : (some (angleStart row22714Pattern row22714Cuts (205265626766245, 206743370393976))) = box22714_1_start := by decide +kernel

private def box22714_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_start.bind (run row22714Orientation.signs 1 0xa395))).map Grid.toRows)
private def box22714_1_gram0_run0 : Option (Grid 12) := box22714_1_gram0_run0Rows.map Grid.ofRows
private theorem box22714_1_gram0_run0_eq : (box22714_1_start.bind (run row22714Orientation.signs 1 0xa395)) = box22714_1_gram0_run0 := by decide +kernel

private theorem box22714_1_gram0_run : box22714_1_start.bind (run row22714Orientation.signs 1 0xa395) = box22714_1_gram0_run0 :=
  box22714_1_gram0_run0_eq

private def box22714_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram0_run0 0 0 1 2 (83111683615492) false).map Grid.toRows)
private def box22714_1_gram0_left : Option (Grid 12) := box22714_1_gram0_leftRows.map Grid.ofRows
private theorem box22714_1_gram0_left_eq : splitChild? row22714Orientation.signs box22714_1_gram0_run0 0 0 1 2 (83111683615492) false = box22714_1_gram0_left := by decide +kernel

private def box22714_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram0_run0 0 0 1 2 (83111683615492) true).map Grid.toRows)
private def box22714_1_gram0_right : Option (Grid 12) := box22714_1_gram0_rightRows.map Grid.ofRows
private theorem box22714_1_gram0_right_eq : splitChild? row22714Orientation.signs box22714_1_gram0_run0 0 0 1 2 (83111683615492) true = box22714_1_gram0_right := by decide +kernel

private def box22714_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram0_left.bind (run row22714Orientation.signs 17 0xa3826490216032106052a132a321502121607320a382a182605232517051a8215021))).map Grid.toRows)
private def box22714_1_gram1_run0 : Option (Grid 12) := box22714_1_gram1_run0Rows.map Grid.ofRows
private theorem box22714_1_gram1_run0_eq : (box22714_1_gram0_left.bind (run row22714Orientation.signs 17 0xa3826490216032106052a132a321502121607320a382a182605232517051a8215021)) = box22714_1_gram1_run0 := by decide +kernel

private theorem box22714_1_gram1_run : box22714_1_gram0_left.bind (run row22714Orientation.signs 17 0xa3826490216032106052a132a321502121607320a382a182605232517051a8215021) = box22714_1_gram1_run0 :=
  box22714_1_gram1_run0_eq

private def box22714_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram1_run0 0 0 1 2 (64886010115040) false).map Grid.toRows)
private def box22714_1_gram1_left : Option (Grid 12) := box22714_1_gram1_leftRows.map Grid.ofRows
private theorem box22714_1_gram1_left_eq : splitChild? row22714Orientation.signs box22714_1_gram1_run0 0 0 1 2 (64886010115040) false = box22714_1_gram1_left := by decide +kernel

private def box22714_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram1_run0 0 0 1 2 (64886010115040) true).map Grid.toRows)
private def box22714_1_gram1_right : Option (Grid 12) := box22714_1_gram1_rightRows.map Grid.ofRows
private theorem box22714_1_gram1_right_eq : splitChild? row22714Orientation.signs box22714_1_gram1_run0 0 0 1 2 (64886010115040) true = box22714_1_gram1_right := by decide +kernel

private def box22714_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram1_left.bind (run row22714Orientation.signs 20 0x87617621215087baa7b8a8b7a7657164a8328132876182613251a641a6217621a321502161203210))).map Grid.toRows)
private def box22714_1_gram2_run0 : Option (Grid 12) := box22714_1_gram2_run0Rows.map Grid.ofRows
private theorem box22714_1_gram2_run0_eq : (box22714_1_gram1_left.bind (run row22714Orientation.signs 20 0x87617621215087baa7b8a8b7a7657164a8328132876182613251a641a6217621a321502161203210)) = box22714_1_gram2_run0 := by decide +kernel

private theorem box22714_1_gram2_run : box22714_1_gram1_left.bind (run row22714Orientation.signs 20 0x87617621215087baa7b8a8b7a7657164a8328132876182613251a641a6217621a321502161203210) = box22714_1_gram2_run0 :=
  box22714_1_gram2_run0_eq

def box22714_1_gram2 : Tree 12 := .close 20 0x87617621215087baa7b8a8b7a7657164a8328132876182613251a641a6217621a321502161203210
private theorem box22714_1_gram2_checked : box22714_1_gram2.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box22714_1_gram2_run (by decide +kernel)

private def box22714_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram1_right.bind (run row22714Orientation.signs 31 0x8162827187baa7b8a8b771a4a182a832a73281328761826187baa7b8a253a382a832a7328132876182618721a321a382a182615281327621732153213210))).map Grid.toRows)
private def box22714_1_gram3_run0 : Option (Grid 12) := box22714_1_gram3_run0Rows.map Grid.ofRows
private theorem box22714_1_gram3_run0_eq : (box22714_1_gram1_right.bind (run row22714Orientation.signs 31 0x8162827187baa7b8a8b771a4a182a832a73281328761826187baa7b8a253a382a832a7328132876182618721a321a382a182615281327621732153213210)) = box22714_1_gram3_run0 := by decide +kernel

private theorem box22714_1_gram3_run : box22714_1_gram1_right.bind (run row22714Orientation.signs 31 0x8162827187baa7b8a8b771a4a182a832a73281328761826187baa7b8a253a382a832a7328132876182618721a321a382a182615281327621732153213210) = box22714_1_gram3_run0 :=
  box22714_1_gram3_run0_eq

def box22714_1_gram3 : Tree 12 := .close 31 0x8162827187baa7b8a8b771a4a182a832a73281328761826187baa7b8a253a382a832a7328132876182618721a321a382a182615281327621732153213210
private theorem box22714_1_gram3_checked : box22714_1_gram3.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box22714_1_gram3_run (by decide +kernel)

def box22714_1_gram1 : Tree 12 := .split 17 0xa3826490216032106052a132a321502121607320a382a182605232517051a8215021 1 2 (64886010115040) box22714_1_gram2 box22714_1_gram3
private theorem box22714_1_gram1_checked : box22714_1_gram1.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box22714_1_gram1_run box22714_1_gram1_left_eq box22714_1_gram1_right_eq box22714_1_gram2_checked box22714_1_gram3_checked

private def box22714_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram0_right.bind (run row22714Orientation.signs 32 0xa382a253a382a83281328261a253a382813282613210a253a3826152a83281328261a321213032108132826121303210a3826152a132813282612130321081322130321021303210a38273826152a8212130321021303210))).map Grid.toRows)
private def box22714_1_gram4_run0 : Option (Grid 12) := box22714_1_gram4_run0Rows.map Grid.ofRows
private theorem box22714_1_gram4_run0_eq : (box22714_1_gram0_right.bind (run row22714Orientation.signs 32 0xa382a253a382a83281328261a253a382813282613210a253a3826152a83281328261a321213032108132826121303210a3826152a132813282612130321081322130321021303210a38273826152a8212130321021303210)) = box22714_1_gram4_run0 := by decide +kernel

private def box22714_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram4_run0.bind (run row22714Orientation.signs 12 0xa382a253a382a83281328261a253a382813282613210a253))).map Grid.toRows)
private def box22714_1_gram4_run32 : Option (Grid 12) := box22714_1_gram4_run32Rows.map Grid.ofRows
private theorem box22714_1_gram4_run32_eq : (box22714_1_gram4_run0.bind (run row22714Orientation.signs 12 0xa382a253a382a83281328261a253a382813282613210a253)) = box22714_1_gram4_run32 := by decide +kernel

private theorem box22714_1_gram4_run : box22714_1_gram0_right.bind (run row22714Orientation.signs 44 0xa382a253a382a83281328261a253a382813282613210a253a3826152a83281328261a321213032108132826121303210a3826152a132813282612130321081322130321021303210a38273826152a8212130321021303210) = box22714_1_gram4_run32 :=
  run_from_eq row22714Orientation.signs 32 12 0xa382a253a382a83281328261a253a382813282613210a253a3826152a83281328261a321213032108132826121303210a3826152a132813282612130321081322130321021303210a38273826152a8212130321021303210 box22714_1_gram4_run0_eq (box22714_1_gram4_run32_eq)

private def box22714_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram4_run32 0 0 1 2 (94685015125522) false).map Grid.toRows)
private def box22714_1_gram4_left : Option (Grid 12) := box22714_1_gram4_leftRows.map Grid.ofRows
private theorem box22714_1_gram4_left_eq : splitChild? row22714Orientation.signs box22714_1_gram4_run32 0 0 1 2 (94685015125522) false = box22714_1_gram4_left := by decide +kernel

private def box22714_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22714Orientation.signs box22714_1_gram4_run32 0 0 1 2 (94685015125522) true).map Grid.toRows)
private def box22714_1_gram4_right : Option (Grid 12) := box22714_1_gram4_rightRows.map Grid.ofRows
private theorem box22714_1_gram4_right_eq : splitChild? row22714Orientation.signs box22714_1_gram4_run32 0 0 1 2 (94685015125522) true = box22714_1_gram4_right := by decide +kernel

private def box22714_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram4_left.bind (run row22714Orientation.signs 25 0xa7b8a8b7a832a73287618261762187baa7b871a4a253a3826152a832a732a13281328761826187217621a321732153213210))).map Grid.toRows)
private def box22714_1_gram5_run0 : Option (Grid 12) := box22714_1_gram5_run0Rows.map Grid.ofRows
private theorem box22714_1_gram5_run0_eq : (box22714_1_gram4_left.bind (run row22714Orientation.signs 25 0xa7b8a8b7a832a73287618261762187baa7b871a4a253a3826152a832a732a13281328761826187217621a321732153213210)) = box22714_1_gram5_run0 := by decide +kernel

private theorem box22714_1_gram5_run : box22714_1_gram4_left.bind (run row22714Orientation.signs 25 0xa7b8a8b7a832a73287618261762187baa7b871a4a253a3826152a832a732a13281328761826187217621a321732153213210) = box22714_1_gram5_run0 :=
  box22714_1_gram5_run0_eq

def box22714_1_gram5 : Tree 12 := .close 25 0xa7b8a8b7a832a73287618261762187baa7b871a4a253a3826152a832a732a13281328761826187217621a321732153213210
private theorem box22714_1_gram5_checked : box22714_1_gram5.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box22714_1_gram5_run (by decide +kernel)

private def box22714_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22714_1_gram4_right.bind (run row22714Orientation.signs 26 0x87baa7b8a8b7a832a732876182617621a32173212130321087ba71a4a253a3826152a832a732a132813282617321532121303210))).map Grid.toRows)
private def box22714_1_gram6_run0 : Option (Grid 12) := box22714_1_gram6_run0Rows.map Grid.ofRows
private theorem box22714_1_gram6_run0_eq : (box22714_1_gram4_right.bind (run row22714Orientation.signs 26 0x87baa7b8a8b7a832a732876182617621a32173212130321087ba71a4a253a3826152a832a732a132813282617321532121303210)) = box22714_1_gram6_run0 := by decide +kernel

private theorem box22714_1_gram6_run : box22714_1_gram4_right.bind (run row22714Orientation.signs 26 0x87baa7b8a8b7a832a732876182617621a32173212130321087ba71a4a253a3826152a832a732a132813282617321532121303210) = box22714_1_gram6_run0 :=
  box22714_1_gram6_run0_eq

def box22714_1_gram6 : Tree 12 := .close 26 0x87baa7b8a8b7a832a732876182617621a32173212130321087ba71a4a253a3826152a832a732a132813282617321532121303210
private theorem box22714_1_gram6_checked : box22714_1_gram6.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box22714_1_gram6_run (by decide +kernel)

def box22714_1_gram4 : Tree 12 := .split 44 0xa382a253a382a83281328261a253a382813282613210a253a3826152a83281328261a321213032108132826121303210a3826152a132813282612130321081322130321021303210a38273826152a8212130321021303210 1 2 (94685015125522) box22714_1_gram5 box22714_1_gram6
private theorem box22714_1_gram4_checked : box22714_1_gram4.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box22714_1_gram4_run box22714_1_gram4_left_eq box22714_1_gram4_right_eq box22714_1_gram5_checked box22714_1_gram6_checked

def box22714_1_gram0 : Tree 12 := .split 1 0xa395 1 2 (83111683615492) box22714_1_gram1 box22714_1_gram4
private theorem box22714_1_gram0_checked : box22714_1_gram0.checkToFrom row22714Orientation.signs (fun _ => false) box22714_1_start = true :=
  Tree.checkToFrom_split_eq box22714_1_gram0_run box22714_1_gram0_left_eq box22714_1_gram0_right_eq box22714_1_gram1_checked box22714_1_gram4_checked

def box22714_1 : CoherenceTree 12 := .box box22714_1_gram0

theorem box22714_1_checked : box22714_1.withAngles row22714Pattern row22714Orientation.signs row22714Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22714Pattern) (s := row22714Orientation.signs) (cuts := row22714Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box22714_1_gram0)
    box22714_1_start_eq box22714_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
