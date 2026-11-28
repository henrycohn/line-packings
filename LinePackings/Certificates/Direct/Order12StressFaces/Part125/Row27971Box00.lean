module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27971Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27971 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27971_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27971Pattern row27971Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box27971_0_start : Option (Grid 12) := box27971_0_startRows.map Grid.ofRows
private theorem box27971_0_start_eq : (some (angleStart row27971Pattern row27971Cuts (203787883138514, 204526754952379))) = box27971_0_start := by decide +kernel

private def box27971_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_start.bind (run row27971Orientation.signs 11 0xa3b963a8a093ba53213063b861b865a8a39585b3b093))).map Grid.toRows)
private def box27971_0_gram0_run0 : Option (Grid 12) := box27971_0_gram0_run0Rows.map Grid.ofRows
private theorem box27971_0_gram0_run0_eq : (box27971_0_start.bind (run row27971Orientation.signs 11 0xa3b963a8a093ba53213063b861b865a8a39585b3b093)) = box27971_0_gram0_run0 := by decide +kernel

private theorem box27971_0_gram0_run : box27971_0_start.bind (run row27971Orientation.signs 11 0xa3b963a8a093ba53213063b861b865a8a39585b3b093) = box27971_0_gram0_run0 :=
  box27971_0_gram0_run0_eq

private def box27971_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_0_gram0_run0 0 0 1 11 (96683867097977) false).map Grid.toRows)
private def box27971_0_gram0_left : Option (Grid 12) := box27971_0_gram0_leftRows.map Grid.ofRows
private theorem box27971_0_gram0_left_eq : splitChild? row27971Orientation.signs box27971_0_gram0_run0 0 0 1 11 (96683867097977) false = box27971_0_gram0_left := by decide +kernel

private def box27971_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_0_gram0_run0 0 0 1 11 (96683867097977) true).map Grid.toRows)
private def box27971_0_gram0_right : Option (Grid 12) := box27971_0_gram0_rightRows.map Grid.ofRows
private theorem box27971_0_gram0_right_eq : splitChild? row27971Orientation.signs box27971_0_gram0_run0 0 0 1 11 (96683867097977) true = box27971_0_gram0_right := by decide +kernel

private def box27971_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_gram0_left.bind (run row27971Orientation.signs 5 0x437173b891b8a095b781))).map Grid.toRows)
private def box27971_0_gram1_run0 : Option (Grid 12) := box27971_0_gram1_run0Rows.map Grid.ofRows
private theorem box27971_0_gram1_run0_eq : (box27971_0_gram0_left.bind (run row27971Orientation.signs 5 0x437173b891b8a095b781)) = box27971_0_gram1_run0 := by decide +kernel

private theorem box27971_0_gram1_run : box27971_0_gram0_left.bind (run row27971Orientation.signs 5 0x437173b891b8a095b781) = box27971_0_gram1_run0 :=
  box27971_0_gram1_run0_eq

private def box27971_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_0_gram1_run0 0 0 1 11 (55146872585943) false).map Grid.toRows)
private def box27971_0_gram1_left : Option (Grid 12) := box27971_0_gram1_leftRows.map Grid.ofRows
private theorem box27971_0_gram1_left_eq : splitChild? row27971Orientation.signs box27971_0_gram1_run0 0 0 1 11 (55146872585943) false = box27971_0_gram1_left := by decide +kernel

private def box27971_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27971Orientation.signs box27971_0_gram1_run0 0 0 1 11 (55146872585943) true).map Grid.toRows)
private def box27971_0_gram1_right : Option (Grid 12) := box27971_0_gram1_rightRows.map Grid.ofRows
private theorem box27971_0_gram1_right_eq : splitChild? row27971Orientation.signs box27971_0_gram1_run0 0 0 1 11 (55146872585943) true = box27971_0_gram1_right := by decide +kernel

private def box27971_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_gram1_left.bind (run row27971Orientation.signs 21 0xa086a043607276b143b1b781708161b061a860a8a0b6a19571b491b381b380b3b45343b1b781b451b031))).map Grid.toRows)
private def box27971_0_gram2_run0 : Option (Grid 12) := box27971_0_gram2_run0Rows.map Grid.ofRows
private theorem box27971_0_gram2_run0_eq : (box27971_0_gram1_left.bind (run row27971Orientation.signs 21 0xa086a043607276b143b1b781708161b061a860a8a0b6a19571b491b381b380b3b45343b1b781b451b031)) = box27971_0_gram2_run0 := by decide +kernel

private theorem box27971_0_gram2_run : box27971_0_gram1_left.bind (run row27971Orientation.signs 21 0xa086a043607276b143b1b781708161b061a860a8a0b6a19571b491b381b380b3b45343b1b781b451b031) = box27971_0_gram2_run0 :=
  box27971_0_gram2_run0_eq

def box27971_0_gram2 : Tree 12 := .close 21 0xa086a043607276b143b1b781708161b061a860a8a0b6a19571b491b381b380b3b45343b1b781b451b031
private theorem box27971_0_gram2_checked : box27971_0_gram2.checkToFrom row27971Orientation.signs (fun _ => false) box27971_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27971_0_gram2_run (by decide +kernel)

private def box27971_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_gram1_right.bind (run row27971Orientation.signs 32 0x632132a06180a2302130a3206320a08632a552a3a253a07260727681708161b0321061a860a85297a2b652b6a0b681936072706275b1b781a781768170816081927161b021b0b21075b491b381b361b380b3a04343b1b451b031))).map Grid.toRows)
private def box27971_0_gram3_run0 : Option (Grid 12) := box27971_0_gram3_run0Rows.map Grid.ofRows
private theorem box27971_0_gram3_run0_eq : (box27971_0_gram1_right.bind (run row27971Orientation.signs 32 0x632132a06180a2302130a3206320a08632a552a3a253a07260727681708161b0321061a860a85297a2b652b6a0b681936072706275b1b781a781768170816081927161b021b0b21075b491b381b361b380b3a04343b1b451b031)) = box27971_0_gram3_run0 := by decide +kernel

private def box27971_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_gram3_run0.bind (run row27971Orientation.signs 13 0x632132a06180a2302130a3206320a08632a552a3a253a0726072))).map Grid.toRows)
private def box27971_0_gram3_run32 : Option (Grid 12) := box27971_0_gram3_run32Rows.map Grid.ofRows
private theorem box27971_0_gram3_run32_eq : (box27971_0_gram3_run0.bind (run row27971Orientation.signs 13 0x632132a06180a2302130a3206320a08632a552a3a253a0726072)) = box27971_0_gram3_run32 := by decide +kernel

private theorem box27971_0_gram3_run : box27971_0_gram1_right.bind (run row27971Orientation.signs 45 0x632132a06180a2302130a3206320a08632a552a3a253a07260727681708161b0321061a860a85297a2b652b6a0b681936072706275b1b781a781768170816081927161b021b0b21075b491b381b361b380b3a04343b1b451b031) = box27971_0_gram3_run32 :=
  run_from_eq row27971Orientation.signs 32 13 0x632132a06180a2302130a3206320a08632a552a3a253a07260727681708161b0321061a860a85297a2b652b6a0b681936072706275b1b781a781768170816081927161b021b0b21075b491b381b361b380b3a04343b1b451b031 box27971_0_gram3_run0_eq (box27971_0_gram3_run32_eq)

def box27971_0_gram3 : Tree 12 := .close 45 0x632132a06180a2302130a3206320a08632a552a3a253a07260727681708161b0321061a860a85297a2b652b6a0b681936072706275b1b781a781768170816081927161b021b0b21075b491b381b361b380b3a04343b1b451b031
private theorem box27971_0_gram3_checked : box27971_0_gram3.checkToFrom row27971Orientation.signs (fun _ => false) box27971_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27971_0_gram3_run (by decide +kernel)

def box27971_0_gram1 : Tree 12 := .split 5 0x437173b891b8a095b781 1 11 (55146872585943) box27971_0_gram2 box27971_0_gram3
private theorem box27971_0_gram1_checked : box27971_0_gram1.checkToFrom row27971Orientation.signs (fun _ => false) box27971_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27971_0_gram1_run box27971_0_gram1_left_eq box27971_0_gram1_right_eq box27971_0_gram2_checked box27971_0_gram3_checked

private def box27971_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27971_0_gram0_right.bind (run row27971Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27971_0_gram4_run0 : Option (Grid 12) := box27971_0_gram4_run0Rows.map Grid.ofRows
private theorem box27971_0_gram4_run0_eq : (box27971_0_gram0_right.bind (run row27971Orientation.signs 1 0x41b5)) = box27971_0_gram4_run0 := by decide +kernel

private theorem box27971_0_gram4_run : box27971_0_gram0_right.bind (run row27971Orientation.signs 1 0x41b5) = box27971_0_gram4_run0 :=
  box27971_0_gram4_run0_eq

def box27971_0_gram4 : Tree 12 := .close 1 0x41b5
private theorem box27971_0_gram4_checked : box27971_0_gram4.checkToFrom row27971Orientation.signs (fun _ => false) box27971_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27971_0_gram4_run (by decide +kernel)

def box27971_0_gram0 : Tree 12 := .split 11 0xa3b963a8a093ba53213063b861b865a8a39585b3b093 1 11 (96683867097977) box27971_0_gram1 box27971_0_gram4
private theorem box27971_0_gram0_checked : box27971_0_gram0.checkToFrom row27971Orientation.signs (fun _ => false) box27971_0_start = true :=
  Tree.checkToFrom_split_eq box27971_0_gram0_run box27971_0_gram0_left_eq box27971_0_gram0_right_eq box27971_0_gram1_checked box27971_0_gram4_checked

def box27971_0 : CoherenceTree 12 := .box box27971_0_gram0

theorem box27971_0_checked : box27971_0.withAngles row27971Pattern row27971Orientation.signs row27971Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27971Pattern) (s := row27971Orientation.signs) (cuts := row27971Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box27971_0_gram0)
    box27971_0_start_eq box27971_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
