module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27971_4_start : Option (Grid 12) := box27971_4_startRows.map Grid.ofRows
private theorem box27971_4_start_eq : (some (angleStart row27971Pattern row27971Cuts (206373934487043, 206743370393976))) = box27971_4_start := by decide +kernel

private def box27971_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_start.bind (run row27971Orientation.signs 11 0xa0932130321063b861b8b198a39595b3b09321303210))).map Grid.toRows)
private def box27971_4_gram0_run0 : Option (Grid 12) := box27971_4_gram0_run0Rows.map Grid.ofRows
private theorem box27971_4_gram0_run0_eq : (box27971_4_start.bind (run row27971Orientation.signs 11 0xa0932130321063b861b8b198a39595b3b09321303210)) = box27971_4_gram0_run0 := by decide +kernel

private theorem box27971_4_gram0_run : box27971_4_start.bind (run row27971Orientation.signs 11 0xa0932130321063b861b8b198a39595b3b09321303210) = box27971_4_gram0_run0 :=
  box27971_4_gram0_run0_eq

private def box27971_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_4_gram0_run0 0 0 1 11 (95062198068473) false).map Grid.toRows)
private def box27971_4_gram0_left : Option (Grid 12) := box27971_4_gram0_leftRows.map Grid.ofRows
private theorem box27971_4_gram0_left_eq : splitChild? row27971Orientation.signs box27971_4_gram0_run0 0 0 1 11 (95062198068473) false = box27971_4_gram0_left := by decide +kernel

private def box27971_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_4_gram0_run0 0 0 1 11 (95062198068473) true).map Grid.toRows)
private def box27971_4_gram0_right : Option (Grid 12) := box27971_4_gram0_rightRows.map Grid.ofRows
private theorem box27971_4_gram0_right_eq : splitChild? row27971Orientation.signs box27971_4_gram0_run0 0 0 1 11 (95062198068473) true = box27971_4_gram0_right := by decide +kernel

private def box27971_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_gram0_left.bind (run row27971Orientation.signs 5 0x437173b8b78191b881b3))).map Grid.toRows)
private def box27971_4_gram1_run0 : Option (Grid 12) := box27971_4_gram1_run0Rows.map Grid.ofRows
private theorem box27971_4_gram1_run0_eq : (box27971_4_gram0_left.bind (run row27971Orientation.signs 5 0x437173b8b78191b881b3)) = box27971_4_gram1_run0 := by decide +kernel

private theorem box27971_4_gram1_run : box27971_4_gram0_left.bind (run row27971Orientation.signs 5 0x437173b8b78191b881b3) = box27971_4_gram1_run0 :=
  box27971_4_gram1_run0_eq

private def box27971_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_4_gram1_run0 0 0 1 11 (58104399770626) false).map Grid.toRows)
private def box27971_4_gram1_left : Option (Grid 12) := box27971_4_gram1_leftRows.map Grid.ofRows
private theorem box27971_4_gram1_left_eq : splitChild? row27971Orientation.signs box27971_4_gram1_run0 0 0 1 11 (58104399770626) false = box27971_4_gram1_left := by decide +kernel

private def box27971_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_4_gram1_run0 0 0 1 11 (58104399770626) true).map Grid.toRows)
private def box27971_4_gram1_right : Option (Grid 12) := box27971_4_gram1_rightRows.map Grid.ofRows
private theorem box27971_4_gram1_right_eq : splitChild? row27971Orientation.signs box27971_4_gram1_run0 0 0 1 11 (58104399770626) true = box27971_4_gram1_right := by decide +kernel

private def box27971_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_gram1_left.bind (run row27971Orientation.signs 27 0xb261b231218082306120321060a821b6a0b6ba43b043a04343b1a081608161b021b0b21061a8a19591b381b380b3b45343b1b451b031))).map Grid.toRows)
private def box27971_4_gram2_run0 : Option (Grid 12) := box27971_4_gram2_run0Rows.map Grid.ofRows
private theorem box27971_4_gram2_run0_eq : (box27971_4_gram1_left.bind (run row27971Orientation.signs 27 0xb261b231218082306120321060a821b6a0b6ba43b043a04343b1a081608161b021b0b21061a8a19591b381b380b3b45343b1b451b031)) = box27971_4_gram2_run0 := by decide +kernel

private theorem box27971_4_gram2_run : box27971_4_gram1_left.bind (run row27971Orientation.signs 27 0xb261b231218082306120321060a821b6a0b6ba43b043a04343b1a081608161b021b0b21061a8a19591b381b380b3b45343b1b451b031) = box27971_4_gram2_run0 :=
  box27971_4_gram2_run0_eq

def box27971_4_gram2 : Tree 12 := .close 27 0xb261b231218082306120321060a821b6a0b6ba43b043a04343b1a081608161b021b0b21061a8a19591b381b380b3b45343b1b451b031
private theorem box27971_4_gram2_checked : box27971_4_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_4_gram2_run (by decide +kernel)

private def box27971_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_gram1_right.bind (run row27971Orientation.signs 32 0x32103287218782a6a28332b182712180321082a6a253827152b021b0b2a6a253321073b85297a2b68193ba5375b1b781927121b0b2105210a39575b4b27495b391b381b380b353b150b1b781b451b031))).map Grid.toRows)
private def box27971_4_gram3_run0 : Option (Grid 12) := box27971_4_gram3_run0Rows.map Grid.ofRows
private theorem box27971_4_gram3_run0_eq : (box27971_4_gram1_right.bind (run row27971Orientation.signs 32 0x32103287218782a6a28332b182712180321082a6a253827152b021b0b2a6a253321073b85297a2b68193ba5375b1b781927121b0b2105210a39575b4b27495b391b381b380b353b150b1b781b451b031)) = box27971_4_gram3_run0 := by decide +kernel

private def box27971_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_gram3_run0.bind (run row27971Orientation.signs 8 0x32103287218782a6a28332b182712180))).map Grid.toRows)
private def box27971_4_gram3_run32 : Option (Grid 12) := box27971_4_gram3_run32Rows.map Grid.ofRows
private theorem box27971_4_gram3_run32_eq : (box27971_4_gram3_run0.bind (run row27971Orientation.signs 8 0x32103287218782a6a28332b182712180)) = box27971_4_gram3_run32 := by decide +kernel

private theorem box27971_4_gram3_run : box27971_4_gram1_right.bind (run row27971Orientation.signs 40 0x32103287218782a6a28332b182712180321082a6a253827152b021b0b2a6a253321073b85297a2b68193ba5375b1b781927121b0b2105210a39575b4b27495b391b381b380b353b150b1b781b451b031) = box27971_4_gram3_run32 :=
  run_from_eq row27971Orientation.signs 32 8 0x32103287218782a6a28332b182712180321082a6a253827152b021b0b2a6a253321073b85297a2b68193ba5375b1b781927121b0b2105210a39575b4b27495b391b381b380b353b150b1b781b451b031 box27971_4_gram3_run0_eq (box27971_4_gram3_run32_eq)

def box27971_4_gram3 : Tree 12 := .close 40 0x32103287218782a6a28332b182712180321082a6a253827152b021b0b2a6a253321073b85297a2b68193ba5375b1b781927121b0b2105210a39575b4b27495b391b381b380b353b150b1b781b451b031
private theorem box27971_4_gram3_checked : box27971_4_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27971_4_gram3_run (by decide +kernel)

def box27971_4_gram1 : Tree 12 := .split 5 0x437173b8b78191b881b3 1 11 (58104399770626) box27971_4_gram2 box27971_4_gram3
private theorem box27971_4_gram1_checked : box27971_4_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_4_gram1_run box27971_4_gram1_left_eq box27971_4_gram1_right_eq box27971_4_gram2_checked box27971_4_gram3_checked

private def box27971_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_4_gram0_right.bind (run row27971Orientation.signs 30 0x8271826161b021b0b26086b460b46184b064b15481b340b1b451b03164a860b4b15484b1b451b03164a8b15464b3b04384b143b1b45143b8b154b451))).map Grid.toRows)
private def box27971_4_gram4_run0 : Option (Grid 12) := box27971_4_gram4_run0Rows.map Grid.ofRows
private theorem box27971_4_gram4_run0_eq : (box27971_4_gram0_right.bind (run row27971Orientation.signs 30 0x8271826161b021b0b26086b460b46184b064b15481b340b1b451b03164a860b4b15484b1b451b03164a8b15464b3b04384b143b1b45143b8b154b451)) = box27971_4_gram4_run0 := by decide +kernel

private theorem box27971_4_gram4_run : box27971_4_gram0_right.bind (run row27971Orientation.signs 30 0x8271826161b021b0b26086b460b46184b064b15481b340b1b451b03164a860b4b15484b1b451b03164a8b15464b3b04384b143b1b45143b8b154b451) = box27971_4_gram4_run0 :=
  box27971_4_gram4_run0_eq

def box27971_4_gram4 : Tree 12 := .close 30 0x8271826161b021b0b26086b460b46184b064b15481b340b1b451b03164a860b4b15484b1b451b03164a8b15464b3b04384b143b1b45143b8b154b451
private theorem box27971_4_gram4_checked : box27971_4_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_4_gram4_run (by decide +kernel)

def box27971_4_gram0 : Tree 12 := .split 11 0xa0932130321063b861b8b198a39595b3b09321303210 1 11 (95062198068473) box27971_4_gram1 box27971_4_gram4
private theorem box27971_4_gram0_checked : box27971_4_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_4_start = true :=
  Tree.checkToFrom_split_eq box27971_4_gram0_run box27971_4_gram0_left_eq box27971_4_gram0_right_eq box27971_4_gram1_checked box27971_4_gram4_checked

def box27971_4 : CoherenceTree 12 := .box box27971_4_gram0

theorem box27971_4_checked : box27971_4.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27971_4_gram0)
    box27971_4_start_eq box27971_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
