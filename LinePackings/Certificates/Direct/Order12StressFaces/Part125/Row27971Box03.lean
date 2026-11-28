module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27971_3_start : Option (Grid 12) := box27971_3_startRows.map Grid.ofRows
private theorem box27971_3_start_eq : (some (angleStart row27971Pattern row27971Cuts (206004498580110, 206373934487043))) = box27971_3_start := by decide +kernel

private def box27971_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_start.bind (run row27971Orientation.signs 12 0x21303210213032102130321063b861b8b198a395b0932130))).map Grid.toRows)
private def box27971_3_gram0_run0 : Option (Grid 12) := box27971_3_gram0_run0Rows.map Grid.ofRows
private theorem box27971_3_gram0_run0_eq : (box27971_3_start.bind (run row27971Orientation.signs 12 0x21303210213032102130321063b861b8b198a395b0932130)) = box27971_3_gram0_run0 := by decide +kernel

private theorem box27971_3_gram0_run : box27971_3_start.bind (run row27971Orientation.signs 12 0x21303210213032102130321063b861b8b198a395b0932130) = box27971_3_gram0_run0 :=
  box27971_3_gram0_run0_eq

private def box27971_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_3_gram0_run0 0 0 1 11 (95193130922285) false).map Grid.toRows)
private def box27971_3_gram0_left : Option (Grid 12) := box27971_3_gram0_leftRows.map Grid.ofRows
private theorem box27971_3_gram0_left_eq : splitChild? row27971Orientation.signs box27971_3_gram0_run0 0 0 1 11 (95193130922285) false = box27971_3_gram0_left := by decide +kernel

private def box27971_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_3_gram0_run0 0 0 1 11 (95193130922285) true).map Grid.toRows)
private def box27971_3_gram0_right : Option (Grid 12) := box27971_3_gram0_rightRows.map Grid.ofRows
private theorem box27971_3_gram0_right_eq : splitChild? row27971Orientation.signs box27971_3_gram0_run0 0 0 1 11 (95193130922285) true = box27971_3_gram0_right := by decide +kernel

private def box27971_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_gram0_left.bind (run row27971Orientation.signs 2 0x91b8a093))).map Grid.toRows)
private def box27971_3_gram1_run0 : Option (Grid 12) := box27971_3_gram1_run0Rows.map Grid.ofRows
private theorem box27971_3_gram1_run0_eq : (box27971_3_gram0_left.bind (run row27971Orientation.signs 2 0x91b8a093)) = box27971_3_gram1_run0 := by decide +kernel

private theorem box27971_3_gram1_run : box27971_3_gram0_left.bind (run row27971Orientation.signs 2 0x91b8a093) = box27971_3_gram1_run0 :=
  box27971_3_gram1_run0_eq

private def box27971_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_3_gram1_run0 0 0 1 11 (57628619504131) false).map Grid.toRows)
private def box27971_3_gram1_left : Option (Grid 12) := box27971_3_gram1_leftRows.map Grid.ofRows
private theorem box27971_3_gram1_left_eq : splitChild? row27971Orientation.signs box27971_3_gram1_run0 0 0 1 11 (57628619504131) false = box27971_3_gram1_left := by decide +kernel

private def box27971_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_3_gram1_run0 0 0 1 11 (57628619504131) true).map Grid.toRows)
private def box27971_3_gram1_right : Option (Grid 12) := box27971_3_gram1_rightRows.map Grid.ofRows
private theorem box27971_3_gram1_right_eq : splitChild? row27971Orientation.signs box27971_3_gram1_run0 0 0 1 11 (57628619504131) true = box27971_3_gram1_right := by decide +kernel

private def box27971_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031))).map Grid.toRows)
private def box27971_3_gram2_run0 : Option (Grid 12) := box27971_3_gram2_run0Rows.map Grid.ofRows
private theorem box27971_3_gram2_run0_eq : (box27971_3_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031)) = box27971_3_gram2_run0 := by decide +kernel

private theorem box27971_3_gram2_run : box27971_3_gram1_left.bind (run row27971Orientation.signs 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031) = box27971_3_gram2_run0 :=
  box27971_3_gram2_run0_eq

def box27971_3_gram2 : Tree 12 := .close 14 0x8120821021b682b38193827161b0b21061a8a19591b381b380b3b031
private theorem box27971_3_gram2_checked : box27971_3_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_3_gram2_run (by decide +kernel)

private def box27971_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_gram1_right.bind (run row27971Orientation.signs 32 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53a2533210a3b95297a2b6a0958193ba5375b1b78160819271903161b021b0b2105210a39575b4b27495b391b381b361b380b3504353b143b150b1b781b451b031))).map Grid.toRows)
private def box27971_3_gram3_run0 : Option (Grid 12) := box27971_3_gram3_run0Rows.map Grid.ofRows
private theorem box27971_3_gram3_run0_eq : (box27971_3_gram1_right.bind (run row27971Orientation.signs 32 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53a2533210a3b95297a2b6a0958193ba5375b1b78160819271903161b021b0b2105210a39575b4b27495b391b381b361b380b3504353b143b150b1b781b451b031)) = box27971_3_gram3_run0 := by decide +kernel

private def box27971_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_gram3_run0.bind (run row27971Orientation.signs 27 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53))).map Grid.toRows)
private def box27971_3_gram3_run32 : Option (Grid 12) := box27971_3_gram3_run32Rows.map Grid.ofRows
private theorem box27971_3_gram3_run32_eq : (box27971_3_gram3_run0.bind (run row27971Orientation.signs 27 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53)) = box27971_3_gram3_run32 := by decide +kernel

private theorem box27971_3_gram3_run : box27971_3_gram1_right.bind (run row27971Orientation.signs 59 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53a2533210a3b95297a2b6a0958193ba5375b1b78160819271903161b021b0b2105210a39575b4b27495b391b381b361b380b3504353b143b150b1b781b451b031) = box27971_3_gram3_run32 :=
  run_from_eq row27971Orientation.signs 32 27 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53a2533210a3b95297a2b6a0958193ba5375b1b78160819271903161b021b0b2105210a39575b4b27495b391b381b361b380b3504353b143b150b1b781b451b031 box27971_3_gram3_run0_eq (box27971_3_gram3_run32_eq)

def box27971_3_gram3 : Tree 12 := .close 59 0xb162613232b1b281827121306320321032a860a82187a2b6b2a682a661b3a253a06232b1827152b021b0a3b963a860a8a0b6b2a6ba53a2533210a3b95297a2b6a0958193ba5375b1b78160819271903161b021b0b2105210a39575b4b27495b391b381b361b380b3504353b143b150b1b781b451b031
private theorem box27971_3_gram3_checked : box27971_3_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27971_3_gram3_run (by decide +kernel)

def box27971_3_gram1 : Tree 12 := .split 2 0x91b8a093 1 11 (57628619504131) box27971_3_gram2 box27971_3_gram3
private theorem box27971_3_gram1_checked : box27971_3_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_3_gram1_run box27971_3_gram1_left_eq box27971_3_gram1_right_eq box27971_3_gram2_checked box27971_3_gram3_checked

private def box27971_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_3_gram0_right.bind (run row27971Orientation.signs 32 0x32103287218782a6739586b495b381b375b153b1b781a2818271b45121b064a871b4a184b274b15481b384b1b781b451b03171b4b154b451b15464b3b781b451))).map Grid.toRows)
private def box27971_3_gram4_run0 : Option (Grid 12) := box27971_3_gram4_run0Rows.map Grid.ofRows
private theorem box27971_3_gram4_run0_eq : (box27971_3_gram0_right.bind (run row27971Orientation.signs 32 0x32103287218782a6739586b495b381b375b153b1b781a2818271b45121b064a871b4a184b274b15481b384b1b781b451b03171b4b154b451b15464b3b781b451)) = box27971_3_gram4_run0 := by decide +kernel

private theorem box27971_3_gram4_run : box27971_3_gram0_right.bind (run row27971Orientation.signs 32 0x32103287218782a6739586b495b381b375b153b1b781a2818271b45121b064a871b4a184b274b15481b384b1b781b451b03171b4b154b451b15464b3b781b451) = box27971_3_gram4_run0 :=
  box27971_3_gram4_run0_eq

def box27971_3_gram4 : Tree 12 := .close 32 0x32103287218782a6739586b495b381b375b153b1b781a2818271b45121b064a871b4a184b274b15481b384b1b781b451b03171b4b154b451b15464b3b781b451
private theorem box27971_3_gram4_checked : box27971_3_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_3_gram4_run (by decide +kernel)

def box27971_3_gram0 : Tree 12 := .split 12 0x21303210213032102130321063b861b8b198a395b0932130 1 11 (95193130922285) box27971_3_gram1 box27971_3_gram4
private theorem box27971_3_gram0_checked : box27971_3_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_3_start = true :=
  Tree.checkToFrom_split_eq box27971_3_gram0_run box27971_3_gram0_left_eq box27971_3_gram0_right_eq box27971_3_gram1_checked box27971_3_gram4_checked

def box27971_3 : CoherenceTree 12 := .box box27971_3_gram0

theorem box27971_3_checked : box27971_3.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27971_3_gram0)
    box27971_3_start_eq box27971_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
