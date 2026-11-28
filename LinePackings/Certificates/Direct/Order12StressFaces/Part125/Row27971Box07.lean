module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27971_7_start : Option (Grid 12) := box27971_7_startRows.map Grid.ofRows
private theorem box27971_7_start_eq : (some (angleStart row27971Pattern row27971Cuts (207482242207841, 207851678114774))) = box27971_7_start := by decide +kernel

private def box27971_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_start.bind (run row27971Orientation.signs 16 0x32102130321021303210213032102130321063b861b8b198b286b09382712130))).map Grid.toRows)
private def box27971_7_gram0_run0 : Option (Grid 12) := box27971_7_gram0_run0Rows.map Grid.ofRows
private theorem box27971_7_gram0_run0_eq : (box27971_7_start.bind (run row27971Orientation.signs 16 0x32102130321021303210213032102130321063b861b8b198b286b09382712130)) = box27971_7_gram0_run0 := by decide +kernel

private theorem box27971_7_gram0_run : box27971_7_start.bind (run row27971Orientation.signs 16 0x32102130321021303210213032102130321063b861b8b198b286b09382712130) = box27971_7_gram0_run0 :=
  box27971_7_gram0_run0_eq

private def box27971_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram0_run0 0 0 1 11 (94652287532808) false).map Grid.toRows)
private def box27971_7_gram0_left : Option (Grid 12) := box27971_7_gram0_leftRows.map Grid.ofRows
private theorem box27971_7_gram0_left_eq : splitChild? row27971Orientation.signs box27971_7_gram0_run0 0 0 1 11 (94652287532808) false = box27971_7_gram0_left := by decide +kernel

private def box27971_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram0_run0 0 0 1 11 (94652287532808) true).map Grid.toRows)
private def box27971_7_gram0_right : Option (Grid 12) := box27971_7_gram0_rightRows.map Grid.ofRows
private theorem box27971_7_gram0_right_eq : splitChild? row27971Orientation.signs box27971_7_gram0_run0 0 0 1 11 (94652287532808) true = box27971_7_gram0_right := by decide +kernel

private def box27971_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27971_7_gram1_run0 : Option (Grid 12) := box27971_7_gram1_run0Rows.map Grid.ofRows
private theorem box27971_7_gram1_run0_eq : (box27971_7_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3)) = box27971_7_gram1_run0 := by decide +kernel

private theorem box27971_7_gram1_run : box27971_7_gram0_left.bind (run row27971Orientation.signs 2 0x91b881b3) = box27971_7_gram1_run0 :=
  box27971_7_gram1_run0_eq

private def box27971_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram1_run0 0 0 1 11 (59529003198529) false).map Grid.toRows)
private def box27971_7_gram1_left : Option (Grid 12) := box27971_7_gram1_leftRows.map Grid.ofRows
private theorem box27971_7_gram1_left_eq : splitChild? row27971Orientation.signs box27971_7_gram1_run0 0 0 1 11 (59529003198529) false = box27971_7_gram1_left := by decide +kernel

private def box27971_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram1_run0 0 0 1 11 (59529003198529) true).map Grid.toRows)
private def box27971_7_gram1_right : Option (Grid 12) := box27971_7_gram1_rightRows.map Grid.ofRows
private theorem box27971_7_gram1_right_eq : splitChild? row27971Orientation.signs box27971_7_gram1_run0 0 0 1 11 (59529003198529) true = box27971_7_gram1_right := by decide +kernel

private def box27971_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram1_left.bind (run row27971Orientation.signs 27 0x63b2637232b17681b261618021808230b210321073b821b6608180312180b21061a882b3819361b021b0b210a19591b380b3b781b031))).map Grid.toRows)
private def box27971_7_gram2_run0 : Option (Grid 12) := box27971_7_gram2_run0Rows.map Grid.ofRows
private theorem box27971_7_gram2_run0_eq : (box27971_7_gram1_left.bind (run row27971Orientation.signs 27 0x63b2637232b17681b261618021808230b210321073b821b6608180312180b21061a882b3819361b021b0b210a19591b380b3b781b031)) = box27971_7_gram2_run0 := by decide +kernel

private theorem box27971_7_gram2_run : box27971_7_gram1_left.bind (run row27971Orientation.signs 27 0x63b2637232b17681b261618021808230b210321073b821b6608180312180b21061a882b3819361b021b0b210a19591b380b3b781b031) = box27971_7_gram2_run0 :=
  box27971_7_gram2_run0_eq

def box27971_7_gram2 : Tree 12 := .close 27 0x63b2637232b17681b261618021808230b210321073b821b6608180312180b21061a882b3819361b021b0b210a19591b380b3b781b031
private theorem box27971_7_gram2_checked : box27971_7_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_7_gram2_run (by decide +kernel)

private def box27971_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram1_right.bind (run row27971Orientation.signs 32 0xb2a6a253321021b0b2a6a253321021b05297b2a6a25375b1b7819781321052978193ba53927121b05210a39575b4b27495b391b3504353b143b1b781b451b031))).map Grid.toRows)
private def box27971_7_gram3_run0 : Option (Grid 12) := box27971_7_gram3_run0Rows.map Grid.ofRows
private theorem box27971_7_gram3_run0_eq : (box27971_7_gram1_right.bind (run row27971Orientation.signs 32 0xb2a6a253321021b0b2a6a253321021b05297b2a6a25375b1b7819781321052978193ba53927121b05210a39575b4b27495b391b3504353b143b1b781b451b031)) = box27971_7_gram3_run0 := by decide +kernel

private theorem box27971_7_gram3_run : box27971_7_gram1_right.bind (run row27971Orientation.signs 32 0xb2a6a253321021b0b2a6a253321021b05297b2a6a25375b1b7819781321052978193ba53927121b05210a39575b4b27495b391b3504353b143b1b781b451b031) = box27971_7_gram3_run0 :=
  box27971_7_gram3_run0_eq

private def box27971_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram3_run0 0 0 1 11 (77090645365668) false).map Grid.toRows)
private def box27971_7_gram3_left : Option (Grid 12) := box27971_7_gram3_leftRows.map Grid.ofRows
private theorem box27971_7_gram3_left_eq : splitChild? row27971Orientation.signs box27971_7_gram3_run0 0 0 1 11 (77090645365668) false = box27971_7_gram3_left := by decide +kernel

private def box27971_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_7_gram3_run0 0 0 1 11 (77090645365668) true).map Grid.toRows)
private def box27971_7_gram3_right : Option (Grid 12) := box27971_7_gram3_rightRows.map Grid.ofRows
private theorem box27971_7_gram3_right_eq : splitChild? row27971Orientation.signs box27971_7_gram3_run0 0 0 1 11 (77090645365668) true = box27971_7_gram3_right := by decide +kernel

private def box27971_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram3_left.bind (run row27971Orientation.signs 18 0xb21021a8a2b6b2a682a6a19494b381b3a253ba4353b143b132b18271b451b03121b0b210))).map Grid.toRows)
private def box27971_7_gram4_run0 : Option (Grid 12) := box27971_7_gram4_run0Rows.map Grid.ofRows
private theorem box27971_7_gram4_run0_eq : (box27971_7_gram3_left.bind (run row27971Orientation.signs 18 0xb21021a8a2b6b2a682a6a19494b381b3a253ba4353b143b132b18271b451b03121b0b210)) = box27971_7_gram4_run0 := by decide +kernel

private theorem box27971_7_gram4_run : box27971_7_gram3_left.bind (run row27971Orientation.signs 18 0xb21021a8a2b6b2a682a6a19494b381b3a253ba4353b143b132b18271b451b03121b0b210) = box27971_7_gram4_run0 :=
  box27971_7_gram4_run0_eq

def box27971_7_gram4 : Tree 12 := .close 18 0xb21021a8a2b6b2a682a6a19494b381b3a253ba4353b143b132b18271b451b03121b0b210
private theorem box27971_7_gram4_checked : box27971_7_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27971_7_gram4_run (by decide +kernel)

private def box27971_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram3_right.bind (run row27971Orientation.signs 16 0xb162b281827161b021b0b21061a8b2a6a18481b3a253ba4384b153b1b451b031))).map Grid.toRows)
private def box27971_7_gram5_run0 : Option (Grid 12) := box27971_7_gram5_run0Rows.map Grid.ofRows
private theorem box27971_7_gram5_run0_eq : (box27971_7_gram3_right.bind (run row27971Orientation.signs 16 0xb162b281827161b021b0b21061a8b2a6a18481b3a253ba4384b153b1b451b031)) = box27971_7_gram5_run0 := by decide +kernel

private theorem box27971_7_gram5_run : box27971_7_gram3_right.bind (run row27971Orientation.signs 16 0xb162b281827161b021b0b21061a8b2a6a18481b3a253ba4384b153b1b451b031) = box27971_7_gram5_run0 :=
  box27971_7_gram5_run0_eq

def box27971_7_gram5 : Tree 12 := .close 16 0xb162b281827161b021b0b21061a8b2a6a18481b3a253ba4384b153b1b451b031
private theorem box27971_7_gram5_checked : box27971_7_gram5.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27971_7_gram5_run (by decide +kernel)

def box27971_7_gram3 : Tree 12 := .split 32 0xb2a6a253321021b0b2a6a253321021b05297b2a6a25375b1b7819781321052978193ba53927121b05210a39575b4b27495b391b3504353b143b1b781b451b031 1 11 (77090645365668) box27971_7_gram4 box27971_7_gram5
private theorem box27971_7_gram3_checked : box27971_7_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27971_7_gram3_run box27971_7_gram3_left_eq box27971_7_gram3_right_eq box27971_7_gram4_checked box27971_7_gram5_checked

def box27971_7_gram1 : Tree 12 := .split 2 0x91b881b3 1 11 (59529003198529) box27971_7_gram2 box27971_7_gram3
private theorem box27971_7_gram1_checked : box27971_7_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_7_gram1_run box27971_7_gram1_left_eq box27971_7_gram1_right_eq box27971_7_gram2_checked box27971_7_gram3_checked

private def box27971_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram0_right.bind (run row27971Orientation.signs 32 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b140b1a2818271b451b03121b064a871b460b4ba84a184b274b15481b384b1b781b451b03164a871b4b154b451b15464b3b04384b143b1b45143b8b154b781b451))).map Grid.toRows)
private def box27971_7_gram6_run0 : Option (Grid 12) := box27971_7_gram6_run0Rows.map Grid.ofRows
private theorem box27971_7_gram6_run0_eq : (box27971_7_gram0_right.bind (run row27971Orientation.signs 32 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b140b1a2818271b451b03121b064a871b460b4ba84a184b274b15481b384b1b781b451b03164a871b4b154b451b15464b3b04384b143b1b45143b8b154b781b451)) = box27971_7_gram6_run0 := by decide +kernel

private def box27971_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_7_gram6_run0.bind (run row27971Orientation.signs 18 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b1))).map Grid.toRows)
private def box27971_7_gram6_run32 : Option (Grid 12) := box27971_7_gram6_run32Rows.map Grid.ofRows
private theorem box27971_7_gram6_run32_eq : (box27971_7_gram6_run0.bind (run row27971Orientation.signs 18 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b1)) = box27971_7_gram6_run32 := by decide +kernel

private theorem box27971_7_gram6_run : box27971_7_gram0_right.bind (run row27971Orientation.signs 50 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b140b1a2818271b451b03121b064a871b460b4ba84a184b274b15481b384b1b781b451b03164a871b4b154b451b15464b3b04384b143b1b45143b8b154b781b451) = box27971_7_gram6_run32 :=
  run_from_eq row27971Orientation.signs 32 18 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b140b1a2818271b451b03121b064a871b460b4ba84a184b274b15481b384b1b781b451b03164a871b4b154b451b15464b3b04384b143b1b45143b8b154b781b451 box27971_7_gram6_run0_eq (box27971_7_gram6_run32_eq)

def box27971_7_gram6 : Tree 12 := .close 50 0xa2b6a28686b4ba84a862b281a2818271b45121b064a8b2a682a686b4b064b15481b384b140b1a2818271b451b03121b064a871b460b4ba84a184b274b15481b384b1b781b451b03164a871b4b154b451b15464b3b04384b143b1b45143b8b154b781b451
private theorem box27971_7_gram6_checked : box27971_7_gram6.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_7_gram6_run (by decide +kernel)

def box27971_7_gram0 : Tree 12 := .split 16 0x32102130321021303210213032102130321063b861b8b198b286b09382712130 1 11 (94652287532808) box27971_7_gram1 box27971_7_gram6
private theorem box27971_7_gram0_checked : box27971_7_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_7_start = true :=
  Tree.checkToFrom_split_eq box27971_7_gram0_run box27971_7_gram0_left_eq box27971_7_gram0_right_eq box27971_7_gram1_checked box27971_7_gram6_checked

def box27971_7 : CoherenceTree 12 := .box box27971_7_gram0

theorem box27971_7_checked : box27971_7.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27971_7_gram0)
    box27971_7_start_eq box27971_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
