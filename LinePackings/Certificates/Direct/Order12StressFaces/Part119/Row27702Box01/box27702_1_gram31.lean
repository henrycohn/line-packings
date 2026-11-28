module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box01.Bounds

/-! # Gram checks for row 27702 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093))).map Grid.toRows)
private def box27702_1_gram31_run0 : Option (Grid 12) := box27702_1_gram31_run0Rows.map Grid.ofRows
private theorem box27702_1_gram31_run0_eq : (box27702_1_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093)) = box27702_1_gram31_run0 := by decide +kernel

private theorem box27702_1_gram31_run : box27702_1_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093) = box27702_1_gram31_run0 :=
  box27702_1_gram31_run0_eq

private def box27702_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram31_run0 0 0 1 11 (59768838358014) false).map Grid.toRows)
private def box27702_1_gram31_left : Option (Grid 12) := box27702_1_gram31_leftRows.map Grid.ofRows
private theorem box27702_1_gram31_left_eq : splitChild? row27702Orientation.signs box27702_1_gram31_run0 0 0 1 11 (59768838358014) false = box27702_1_gram31_left := by decide +kernel

private def box27702_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram31_run0 0 0 1 11 (59768838358014) true).map Grid.toRows)
private def box27702_1_gram31_right : Option (Grid 12) := box27702_1_gram31_rightRows.map Grid.ofRows
private theorem box27702_1_gram31_right_eq : splitChild? row27702Orientation.signs box27702_1_gram31_run0 0 0 1 11 (59768838358014) true = box27702_1_gram31_right := by decide +kernel

private theorem box27702_1_gram32_run : box27702_1_gram31_left.bind (run row27702Orientation.signs 0 0x0) = box27702_1_gram31_left :=
  run_from_zero row27702Orientation.signs 0 box27702_1_gram31_left

private def box27702_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram31_left 0 0 3 11 (-82262705639214) false).map Grid.toRows)
private def box27702_1_gram32_left : Option (Grid 12) := box27702_1_gram32_leftRows.map Grid.ofRows
private theorem box27702_1_gram32_left_eq : splitChild? row27702Orientation.signs box27702_1_gram31_left 0 0 3 11 (-82262705639214) false = box27702_1_gram32_left := by decide +kernel

private def box27702_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram31_left 0 0 3 11 (-82262705639214) true).map Grid.toRows)
private def box27702_1_gram32_right : Option (Grid 12) := box27702_1_gram32_rightRows.map Grid.ofRows
private theorem box27702_1_gram32_right_eq : splitChild? row27702Orientation.signs box27702_1_gram31_left 0 0 3 11 (-82262705639214) true = box27702_1_gram32_right := by decide +kernel

private def box27702_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1))).map Grid.toRows)
private def box27702_1_gram33_run0 : Option (Grid 12) := box27702_1_gram33_run0Rows.map Grid.ofRows
private theorem box27702_1_gram33_run0_eq : (box27702_1_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1)) = box27702_1_gram33_run0 := by decide +kernel

private theorem box27702_1_gram33_run : box27702_1_gram32_left.bind (run row27702Orientation.signs 3 0x63b9b04343b1) = box27702_1_gram33_run0 :=
  box27702_1_gram33_run0_eq

private def box27702_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram33_run0 0 0 1 11 (37224786293827) false).map Grid.toRows)
private def box27702_1_gram33_left : Option (Grid 12) := box27702_1_gram33_leftRows.map Grid.ofRows
private theorem box27702_1_gram33_left_eq : splitChild? row27702Orientation.signs box27702_1_gram33_run0 0 0 1 11 (37224786293827) false = box27702_1_gram33_left := by decide +kernel

private def box27702_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram33_run0 0 0 1 11 (37224786293827) true).map Grid.toRows)
private def box27702_1_gram33_right : Option (Grid 12) := box27702_1_gram33_rightRows.map Grid.ofRows
private theorem box27702_1_gram33_right_eq : splitChild? row27702Orientation.signs box27702_1_gram33_run0 0 0 1 11 (37224786293827) true = box27702_1_gram33_right := by decide +kernel

private def box27702_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram33_left.bind (run row27702Orientation.signs 15 0x321032b992b6b263b2612130321032b621b0b210619464b3914343b1b031))).map Grid.toRows)
private def box27702_1_gram34_run0 : Option (Grid 12) := box27702_1_gram34_run0Rows.map Grid.ofRows
private theorem box27702_1_gram34_run0_eq : (box27702_1_gram33_left.bind (run row27702Orientation.signs 15 0x321032b992b6b263b2612130321032b621b0b210619464b3914343b1b031)) = box27702_1_gram34_run0 := by decide +kernel

private theorem box27702_1_gram34_run : box27702_1_gram33_left.bind (run row27702Orientation.signs 15 0x321032b992b6b263b2612130321032b621b0b210619464b3914343b1b031) = box27702_1_gram34_run0 :=
  box27702_1_gram34_run0_eq

def box27702_1_gram34 : Tree 12 := .close 15 0x321032b992b6b263b2612130321032b621b0b210619464b3914343b1b031
private theorem box27702_1_gram34_checked : box27702_1_gram34.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram34_run (by decide +kernel)

private def box27702_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_1_gram35_run0 : Option (Grid 12) := box27702_1_gram35_run0Rows.map Grid.ofRows
private theorem box27702_1_gram35_run0_eq : (box27702_1_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_1_gram35_run0 := by decide +kernel

private theorem box27702_1_gram35_run : box27702_1_gram33_right.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_1_gram35_run0 :=
  box27702_1_gram35_run0_eq

private def box27702_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram35_run0 0 0 3 11 (-102640047191408) false).map Grid.toRows)
private def box27702_1_gram35_left : Option (Grid 12) := box27702_1_gram35_leftRows.map Grid.ofRows
private theorem box27702_1_gram35_left_eq : splitChild? row27702Orientation.signs box27702_1_gram35_run0 0 0 3 11 (-102640047191408) false = box27702_1_gram35_left := by decide +kernel

private def box27702_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram35_run0 0 0 3 11 (-102640047191408) true).map Grid.toRows)
private def box27702_1_gram35_right : Option (Grid 12) := box27702_1_gram35_rightRows.map Grid.ofRows
private theorem box27702_1_gram35_right_eq : splitChild? row27702Orientation.signs box27702_1_gram35_run0 0 0 3 11 (-102640047191408) true = box27702_1_gram35_right := by decide +kernel

private def box27702_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram35_left.bind (run row27702Orientation.signs 32 0xa274a4b3a25343b2a472a2b152b142b12130321042a7a2b5ba8585b152b1b261326161b3819361935263613252b021b03210a4b391b361b385938563b26321b063b9a3b891b8a1b598b365b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_1_gram36_run0 : Option (Grid 12) := box27702_1_gram36_run0Rows.map Grid.ofRows
private theorem box27702_1_gram36_run0_eq : (box27702_1_gram35_left.bind (run row27702Orientation.signs 32 0xa274a4b3a25343b2a472a2b152b142b12130321042a7a2b5ba8585b152b1b261326161b3819361935263613252b021b03210a4b391b361b385938563b26321b063b9a3b891b8a1b598b365b3ba5343b150b1b031)) = box27702_1_gram36_run0 := by decide +kernel

private def box27702_1_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram36_run0.bind (run row27702Orientation.signs 10 0xa274a4b3a25343b2a472a2b152b142b121303210))).map Grid.toRows)
private def box27702_1_gram36_run32 : Option (Grid 12) := box27702_1_gram36_run32Rows.map Grid.ofRows
private theorem box27702_1_gram36_run32_eq : (box27702_1_gram36_run0.bind (run row27702Orientation.signs 10 0xa274a4b3a25343b2a472a2b152b142b121303210)) = box27702_1_gram36_run32 := by decide +kernel

private theorem box27702_1_gram36_run : box27702_1_gram35_left.bind (run row27702Orientation.signs 42 0xa274a4b3a25343b2a472a2b152b142b12130321042a7a2b5ba8585b152b1b261326161b3819361935263613252b021b03210a4b391b361b385938563b26321b063b9a3b891b8a1b598b365b3ba5343b150b1b031) = box27702_1_gram36_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xa274a4b3a25343b2a472a2b152b142b12130321042a7a2b5ba8585b152b1b261326161b3819361935263613252b021b03210a4b391b361b385938563b26321b063b9a3b891b8a1b598b365b3ba5343b150b1b031 box27702_1_gram36_run0_eq (box27702_1_gram36_run32_eq)

def box27702_1_gram36 : Tree 12 := .close 42 0xa274a4b3a25343b2a472a2b152b142b12130321042a7a2b5ba8585b152b1b261326161b3819361935263613252b021b03210a4b391b361b385938563b26321b063b9a3b891b8a1b598b365b3ba5343b150b1b031
private theorem box27702_1_gram36_checked : box27702_1_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram36_run (by decide +kernel)

private def box27702_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram35_right.bind (run row27702Orientation.signs 6 0xb36232b1b21063b9b263b031))).map Grid.toRows)
private def box27702_1_gram37_run0 : Option (Grid 12) := box27702_1_gram37_run0Rows.map Grid.ofRows
private theorem box27702_1_gram37_run0_eq : (box27702_1_gram35_right.bind (run row27702Orientation.signs 6 0xb36232b1b21063b9b263b031)) = box27702_1_gram37_run0 := by decide +kernel

private theorem box27702_1_gram37_run : box27702_1_gram35_right.bind (run row27702Orientation.signs 6 0xb36232b1b21063b9b263b031) = box27702_1_gram37_run0 :=
  box27702_1_gram37_run0_eq

def box27702_1_gram37 : Tree 12 := .close 6 0xb36232b1b21063b9b263b031
private theorem box27702_1_gram37_checked : box27702_1_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram37_run (by decide +kernel)

def box27702_1_gram35 : Tree 12 := .split 3 0x321021b0b031 3 11 (-102640047191408) box27702_1_gram36 box27702_1_gram37
private theorem box27702_1_gram35_checked : box27702_1_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram35_run box27702_1_gram35_left_eq box27702_1_gram35_right_eq box27702_1_gram36_checked box27702_1_gram37_checked

def box27702_1_gram33 : Tree 12 := .split 3 0x63b9b04343b1 1 11 (37224786293827) box27702_1_gram34 box27702_1_gram35
private theorem box27702_1_gram33_checked : box27702_1_gram33.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram33_run box27702_1_gram33_left_eq box27702_1_gram33_right_eq box27702_1_gram34_checked box27702_1_gram35_checked

private def box27702_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram32_right.bind (run row27702Orientation.signs 11 0x312032b621b6619464b39143b21043b963b8b04343b1))).map Grid.toRows)
private def box27702_1_gram38_run0 : Option (Grid 12) := box27702_1_gram38_run0Rows.map Grid.ofRows
private theorem box27702_1_gram38_run0_eq : (box27702_1_gram32_right.bind (run row27702Orientation.signs 11 0x312032b621b6619464b39143b21043b963b8b04343b1)) = box27702_1_gram38_run0 := by decide +kernel

private theorem box27702_1_gram38_run : box27702_1_gram32_right.bind (run row27702Orientation.signs 11 0x312032b621b6619464b39143b21043b963b8b04343b1) = box27702_1_gram38_run0 :=
  box27702_1_gram38_run0_eq

def box27702_1_gram38 : Tree 12 := .close 11 0x312032b621b6619464b39143b21043b963b8b04343b1
private theorem box27702_1_gram38_checked : box27702_1_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram38_run (by decide +kernel)

def box27702_1_gram32 : Tree 12 := .split 0 0x0 3 11 (-82262705639214) box27702_1_gram33 box27702_1_gram38
private theorem box27702_1_gram32_checked : box27702_1_gram32.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram32_run box27702_1_gram32_left_eq box27702_1_gram32_right_eq box27702_1_gram33_checked box27702_1_gram38_checked

private def box27702_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram31_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_1_gram39_run0 : Option (Grid 12) := box27702_1_gram39_run0Rows.map Grid.ofRows
private theorem box27702_1_gram39_run0_eq : (box27702_1_gram31_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_1_gram39_run0 := by decide +kernel

private theorem box27702_1_gram39_run : box27702_1_gram31_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_1_gram39_run0 :=
  box27702_1_gram39_run0_eq

private def box27702_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram39_run0 0 0 3 11 (-82262705639214) false).map Grid.toRows)
private def box27702_1_gram39_left : Option (Grid 12) := box27702_1_gram39_leftRows.map Grid.ofRows
private theorem box27702_1_gram39_left_eq : splitChild? row27702Orientation.signs box27702_1_gram39_run0 0 0 3 11 (-82262705639214) false = box27702_1_gram39_left := by decide +kernel

private def box27702_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram39_run0 0 0 3 11 (-82262705639214) true).map Grid.toRows)
private def box27702_1_gram39_right : Option (Grid 12) := box27702_1_gram39_rightRows.map Grid.ofRows
private theorem box27702_1_gram39_right_eq : splitChild? row27702Orientation.signs box27702_1_gram39_run0 0 0 3 11 (-82262705639214) true = box27702_1_gram39_right := by decide +kernel

private def box27702_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box27702_1_gram40_run0 : Option (Grid 12) := box27702_1_gram40_run0Rows.map Grid.ofRows
private theorem box27702_1_gram40_run0_eq : (box27702_1_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_1_gram40_run0 := by decide +kernel

private theorem box27702_1_gram40_run : box27702_1_gram39_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_1_gram40_run0 :=
  box27702_1_gram40_run0_eq

private def box27702_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram40_run0 0 0 1 11 (82312890422201) false).map Grid.toRows)
private def box27702_1_gram40_left : Option (Grid 12) := box27702_1_gram40_leftRows.map Grid.ofRows
private theorem box27702_1_gram40_left_eq : splitChild? row27702Orientation.signs box27702_1_gram40_run0 0 0 1 11 (82312890422201) false = box27702_1_gram40_left := by decide +kernel

private def box27702_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram40_run0 0 0 1 11 (82312890422201) true).map Grid.toRows)
private def box27702_1_gram40_right : Option (Grid 12) := box27702_1_gram40_rightRows.map Grid.ofRows
private theorem box27702_1_gram40_right_eq : splitChild? row27702Orientation.signs box27702_1_gram40_run0 0 0 1 11 (82312890422201) true = box27702_1_gram40_right := by decide +kernel

private theorem box27702_1_gram41_run : box27702_1_gram40_left.bind (run row27702Orientation.signs 0 0x0) = box27702_1_gram40_left :=
  run_from_zero row27702Orientation.signs 0 box27702_1_gram40_left

private def box27702_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram40_left 0 0 3 11 (-102640047191408) false).map Grid.toRows)
private def box27702_1_gram41_left : Option (Grid 12) := box27702_1_gram41_leftRows.map Grid.ofRows
private theorem box27702_1_gram41_left_eq : splitChild? row27702Orientation.signs box27702_1_gram40_left 0 0 3 11 (-102640047191408) false = box27702_1_gram41_left := by decide +kernel

private def box27702_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram40_left 0 0 3 11 (-102640047191408) true).map Grid.toRows)
private def box27702_1_gram41_right : Option (Grid 12) := box27702_1_gram41_rightRows.map Grid.ofRows
private theorem box27702_1_gram41_right_eq : splitChild? row27702Orientation.signs box27702_1_gram40_left 0 0 3 11 (-102640047191408) true = box27702_1_gram41_right := by decide +kernel

private def box27702_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram41_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031))).map Grid.toRows)
private def box27702_1_gram42_run0 : Option (Grid 12) := box27702_1_gram42_run0Rows.map Grid.ofRows
private theorem box27702_1_gram42_run0_eq : (box27702_1_gram41_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031)) = box27702_1_gram42_run0 := by decide +kernel

private theorem box27702_1_gram42_run : box27702_1_gram41_left.bind (run row27702Orientation.signs 7 0x549063b9a3b898b3ba5350b1b031) = box27702_1_gram42_run0 :=
  box27702_1_gram42_run0_eq

private def box27702_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram42_run0 0 0 1 11 (71040864390107) false).map Grid.toRows)
private def box27702_1_gram42_left : Option (Grid 12) := box27702_1_gram42_leftRows.map Grid.ofRows
private theorem box27702_1_gram42_left_eq : splitChild? row27702Orientation.signs box27702_1_gram42_run0 0 0 1 11 (71040864390107) false = box27702_1_gram42_left := by decide +kernel

private def box27702_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram42_run0 0 0 1 11 (71040864390107) true).map Grid.toRows)
private def box27702_1_gram42_right : Option (Grid 12) := box27702_1_gram42_rightRows.map Grid.ofRows
private theorem box27702_1_gram42_right_eq : splitChild? row27702Orientation.signs box27702_1_gram42_run0 0 0 1 11 (71040864390107) true = box27702_1_gram42_right := by decide +kernel

private def box27702_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram42_left.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031))).map Grid.toRows)
private def box27702_1_gram43_run0 : Option (Grid 12) := box27702_1_gram43_run0Rows.map Grid.ofRows
private theorem box27702_1_gram43_run0_eq : (box27702_1_gram42_left.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031)) = box27702_1_gram43_run0 := by decide +kernel

private theorem box27702_1_gram43_run : box27702_1_gram42_left.bind (run row27702Orientation.signs 28 0xa274a253a472a2b152b142b1b261326121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031) = box27702_1_gram43_run0 :=
  box27702_1_gram43_run0_eq

def box27702_1_gram43 : Tree 12 := .close 28 0xa274a253a472a2b152b142b1b261326121b0321042a761b3b263a2b1b261526121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031
private theorem box27702_1_gram43_checked : box27702_1_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram43_run (by decide +kernel)

private def box27702_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1))).map Grid.toRows)
private def box27702_1_gram44_run0 : Option (Grid 12) := box27702_1_gram44_run0Rows.map Grid.ofRows
private theorem box27702_1_gram44_run0_eq : (box27702_1_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1)) = box27702_1_gram44_run0 := by decide +kernel

private theorem box27702_1_gram44_run : box27702_1_gram42_right.bind (run row27702Orientation.signs 3 0x534154b143b1) = box27702_1_gram44_run0 :=
  box27702_1_gram44_run0_eq

private def box27702_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram44_run0 0 0 3 11 (-112828717967505) false).map Grid.toRows)
private def box27702_1_gram44_left : Option (Grid 12) := box27702_1_gram44_leftRows.map Grid.ofRows
private theorem box27702_1_gram44_left_eq : splitChild? row27702Orientation.signs box27702_1_gram44_run0 0 0 3 11 (-112828717967505) false = box27702_1_gram44_left := by decide +kernel

private def box27702_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram44_run0 0 0 3 11 (-112828717967505) true).map Grid.toRows)
private def box27702_1_gram44_right : Option (Grid 12) := box27702_1_gram44_rightRows.map Grid.ofRows
private theorem box27702_1_gram44_right_eq : splitChild? row27702Orientation.signs box27702_1_gram44_run0 0 0 3 11 (-112828717967505) true = box27702_1_gram44_right := by decide +kernel

private def box27702_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram44_left.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6a2b39083b263b26121b0b4903210a4b880b3908384b150b1b2615261b031216052b6a1b561b38493b0836083ba53809186b963b9a3b861b598b365b391b3ba53))).map Grid.toRows)
private def box27702_1_gram45_run0 : Option (Grid 12) := box27702_1_gram45_run0Rows.map Grid.ofRows
private theorem box27702_1_gram45_run0_eq : (box27702_1_gram44_left.bind (run row27702Orientation.signs 32 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6a2b39083b263b26121b0b4903210a4b880b3908384b150b1b2615261b031216052b6a1b561b38493b0836083ba53809186b963b9a3b861b598b365b391b3ba53)) = box27702_1_gram45_run0 := by decide +kernel

private def box27702_1_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram45_run0.bind (run row27702Orientation.signs 13 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6))).map Grid.toRows)
private def box27702_1_gram45_run32 : Option (Grid 12) := box27702_1_gram45_run32Rows.map Grid.ofRows
private theorem box27702_1_gram45_run32_eq : (box27702_1_gram45_run0.bind (run row27702Orientation.signs 13 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6)) = box27702_1_gram45_run32 := by decide +kernel

private theorem box27702_1_gram45_run : box27702_1_gram44_left.bind (run row27702Orientation.signs 45 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6a2b39083b263b26121b0b4903210a4b880b3908384b150b1b2615261b031216052b6a1b561b38493b0836083ba53809186b963b9a3b861b598b365b391b3ba53) = box27702_1_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6a2b39083b263b26121b0b4903210a4b880b3908384b150b1b2615261b031216052b6a1b561b38493b0836083ba53809186b963b9a3b861b598b365b391b3ba53 box27702_1_gram45_run0_eq (box27702_1_gram45_run32_eq)

def box27702_1_gram45 : Tree 12 := .close 45 0x32a5a274a253a472a2b142b052902130321032b9a4b842a792b6a2b39083b263b26121b0b4903210a4b880b3908384b150b1b2615261b031216052b6a1b561b38493b0836083ba53809186b963b9a3b861b598b365b391b3ba53
private theorem box27702_1_gram45_checked : box27702_1_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram45_run (by decide +kernel)

private def box27702_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram44_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031))).map Grid.toRows)
private def box27702_1_gram46_run0 : Option (Grid 12) := box27702_1_gram46_run0Rows.map Grid.ofRows
private theorem box27702_1_gram46_run0_eq : (box27702_1_gram44_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031)) = box27702_1_gram46_run0 := by decide +kernel

private theorem box27702_1_gram46_run : box27702_1_gram44_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031) = box27702_1_gram46_run0 :=
  box27702_1_gram46_run0_eq

def box27702_1_gram46 : Tree 12 := .close 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031
private theorem box27702_1_gram46_checked : box27702_1_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram46_run (by decide +kernel)

def box27702_1_gram44 : Tree 12 := .split 3 0x534154b143b1 3 11 (-112828717967505) box27702_1_gram45 box27702_1_gram46
private theorem box27702_1_gram44_checked : box27702_1_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram44_run box27702_1_gram44_left_eq box27702_1_gram44_right_eq box27702_1_gram45_checked box27702_1_gram46_checked

def box27702_1_gram42 : Tree 12 := .split 7 0x549063b9a3b898b3ba5350b1b031 1 11 (71040864390107) box27702_1_gram43 box27702_1_gram44
private theorem box27702_1_gram42_checked : box27702_1_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram42_run box27702_1_gram42_left_eq box27702_1_gram42_right_eq box27702_1_gram43_checked box27702_1_gram44_checked

private def box27702_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram41_right.bind (run row27702Orientation.signs 32 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b15361b2615261326121303210a1b5ba8565b3613285b1536132612130321085638163216361323261321086b365b361b321b063b943b961b565b353b143b1b031))).map Grid.toRows)
private def box27702_1_gram47_run0 : Option (Grid 12) := box27702_1_gram47_run0Rows.map Grid.ofRows
private theorem box27702_1_gram47_run0_eq : (box27702_1_gram41_right.bind (run row27702Orientation.signs 32 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b15361b2615261326121303210a1b5ba8565b3613285b1536132612130321085638163216361323261321086b365b361b321b063b943b961b565b353b143b1b031)) = box27702_1_gram47_run0 := by decide +kernel

private def box27702_1_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram47_run0.bind (run row27702Orientation.signs 15 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b1))).map Grid.toRows)
private def box27702_1_gram47_run32 : Option (Grid 12) := box27702_1_gram47_run32Rows.map Grid.ofRows
private theorem box27702_1_gram47_run32_eq : (box27702_1_gram47_run0.bind (run row27702Orientation.signs 15 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b1)) = box27702_1_gram47_run32 := by decide +kernel

private theorem box27702_1_gram47_run : box27702_1_gram41_right.bind (run row27702Orientation.signs 47 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b15361b2615261326121303210a1b5ba8565b3613285b1536132612130321085638163216361323261321086b365b361b321b063b943b961b565b353b143b1b031) = box27702_1_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b15361b2615261326121303210a1b5ba8565b3613285b1536132612130321085638163216361323261321086b365b361b321b063b943b961b565b353b143b1b031 box27702_1_gram47_run0_eq (box27702_1_gram47_run32_eq)

def box27702_1_gram47 : Tree 12 := .close 47 0x43212130321042a7a2b5ba85a4b385635263a472ba3286b1a2b152b142b15361b2615261326121303210a1b5ba8565b3613285b1536132612130321085638163216361323261321086b365b361b321b063b943b961b565b353b143b1b031
private theorem box27702_1_gram47_checked : box27702_1_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram47_run (by decide +kernel)

def box27702_1_gram41 : Tree 12 := .split 0 0x0 3 11 (-102640047191408) box27702_1_gram42 box27702_1_gram47
private theorem box27702_1_gram41_checked : box27702_1_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram40_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram41_run box27702_1_gram41_left_eq box27702_1_gram41_right_eq box27702_1_gram42_checked box27702_1_gram47_checked

private def box27702_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_1_gram48_run0 : Option (Grid 12) := box27702_1_gram48_run0Rows.map Grid.ofRows
private theorem box27702_1_gram48_run0_eq : (box27702_1_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_1_gram48_run0 := by decide +kernel

private theorem box27702_1_gram48_run : box27702_1_gram40_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_1_gram48_run0 :=
  box27702_1_gram48_run0_eq

private def box27702_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram48_run0 0 0 3 11 (-102640047191408) false).map Grid.toRows)
private def box27702_1_gram48_left : Option (Grid 12) := box27702_1_gram48_leftRows.map Grid.ofRows
private theorem box27702_1_gram48_left_eq : splitChild? row27702Orientation.signs box27702_1_gram48_run0 0 0 3 11 (-102640047191408) false = box27702_1_gram48_left := by decide +kernel

private def box27702_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram48_run0 0 0 3 11 (-102640047191408) true).map Grid.toRows)
private def box27702_1_gram48_right : Option (Grid 12) := box27702_1_gram48_rightRows.map Grid.ofRows
private theorem box27702_1_gram48_right_eq : splitChild? row27702Orientation.signs box27702_1_gram48_run0 0 0 3 11 (-102640047191408) true = box27702_1_gram48_right := by decide +kernel

private def box27702_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53))).map Grid.toRows)
private def box27702_1_gram49_run0 : Option (Grid 12) := box27702_1_gram49_run0Rows.map Grid.ofRows
private theorem box27702_1_gram49_run0_eq : (box27702_1_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53)) = box27702_1_gram49_run0 := by decide +kernel

private theorem box27702_1_gram49_run : box27702_1_gram48_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b8a1b598b3ba53) = box27702_1_gram49_run0 :=
  box27702_1_gram49_run0_eq

private def box27702_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram49_run0 0 0 1 11 (93584916454295) false).map Grid.toRows)
private def box27702_1_gram49_left : Option (Grid 12) := box27702_1_gram49_leftRows.map Grid.ofRows
private theorem box27702_1_gram49_left_eq : splitChild? row27702Orientation.signs box27702_1_gram49_run0 0 0 1 11 (93584916454295) false = box27702_1_gram49_left := by decide +kernel

private def box27702_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram49_run0 0 0 1 11 (93584916454295) true).map Grid.toRows)
private def box27702_1_gram49_right : Option (Grid 12) := box27702_1_gram49_rightRows.map Grid.ofRows
private theorem box27702_1_gram49_right_eq : splitChild? row27702Orientation.signs box27702_1_gram49_run0 0 0 1 11 (93584916454295) true = box27702_1_gram49_right := by decide +kernel

private def box27702_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram49_left.bind (run row27702Orientation.signs 3 0x534154b143b1))).map Grid.toRows)
private def box27702_1_gram50_run0 : Option (Grid 12) := box27702_1_gram50_run0Rows.map Grid.ofRows
private theorem box27702_1_gram50_run0_eq : (box27702_1_gram49_left.bind (run row27702Orientation.signs 3 0x534154b143b1)) = box27702_1_gram50_run0 := by decide +kernel

private theorem box27702_1_gram50_run : box27702_1_gram49_left.bind (run row27702Orientation.signs 3 0x534154b143b1) = box27702_1_gram50_run0 :=
  box27702_1_gram50_run0_eq

private def box27702_1_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram50_run0 0 0 3 11 (-112828717967505) false).map Grid.toRows)
private def box27702_1_gram50_left : Option (Grid 12) := box27702_1_gram50_leftRows.map Grid.ofRows
private theorem box27702_1_gram50_left_eq : splitChild? row27702Orientation.signs box27702_1_gram50_run0 0 0 3 11 (-112828717967505) false = box27702_1_gram50_left := by decide +kernel

private def box27702_1_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram50_run0 0 0 3 11 (-112828717967505) true).map Grid.toRows)
private def box27702_1_gram50_right : Option (Grid 12) := box27702_1_gram50_rightRows.map Grid.ofRows
private theorem box27702_1_gram50_right_eq : splitChild? row27702Orientation.signs box27702_1_gram50_run0 0 0 3 11 (-112828717967505) true = box27702_1_gram50_right := by decide +kernel

private def box27702_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram50_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b2633250a4b852b665b38493ba5352b063b9a3b898b3ba5343b150b1b031))).map Grid.toRows)
private def box27702_1_gram51_run0 : Option (Grid 12) := box27702_1_gram51_run0Rows.map Grid.ofRows
private theorem box27702_1_gram51_run0_eq : (box27702_1_gram50_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b2633250a4b852b665b38493ba5352b063b9a3b898b3ba5343b150b1b031)) = box27702_1_gram51_run0 := by decide +kernel

private theorem box27702_1_gram51_run : box27702_1_gram50_left.bind (run row27702Orientation.signs 18 0xb42042a7a2b3b2633250a4b852b665b38493ba5352b063b9a3b898b3ba5343b150b1b031) = box27702_1_gram51_run0 :=
  box27702_1_gram51_run0_eq

def box27702_1_gram51 : Tree 12 := .close 18 0xb42042a7a2b3b2633250a4b852b665b38493ba5352b063b9a3b898b3ba5343b150b1b031
private theorem box27702_1_gram51_checked : box27702_1_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram50_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram51_run (by decide +kernel)

private def box27702_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram50_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b1b0312190a4b892b69083b263b261216084936083809186b963b961b598b365b391b361b3ba53))).map Grid.toRows)
private def box27702_1_gram52_run0 : Option (Grid 12) := box27702_1_gram52_run0Rows.map Grid.ofRows
private theorem box27702_1_gram52_run0_eq : (box27702_1_gram50_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b1b0312190a4b892b69083b263b261216084936083809186b963b961b598b365b391b361b3ba53)) = box27702_1_gram52_run0 := by decide +kernel

private theorem box27702_1_gram52_run : box27702_1_gram50_right.bind (run row27702Orientation.signs 22 0xb42042a7a2b1b0312190a4b892b69083b263b261216084936083809186b963b961b598b365b391b361b3ba53) = box27702_1_gram52_run0 :=
  box27702_1_gram52_run0_eq

def box27702_1_gram52 : Tree 12 := .close 22 0xb42042a7a2b1b0312190a4b892b69083b263b261216084936083809186b963b961b598b365b391b361b3ba53
private theorem box27702_1_gram52_checked : box27702_1_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram50_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram52_run (by decide +kernel)

def box27702_1_gram50 : Tree 12 := .split 3 0x534154b143b1 3 11 (-112828717967505) box27702_1_gram51 box27702_1_gram52
private theorem box27702_1_gram50_checked : box27702_1_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram49_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram50_run box27702_1_gram50_left_eq box27702_1_gram50_right_eq box27702_1_gram51_checked box27702_1_gram52_checked

private def box27702_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram49_right.bind (run row27702Orientation.signs 17 0x9083608380b4b490908380b45341a1b5618464b361b3849384b154b143b1b041b031))).map Grid.toRows)
private def box27702_1_gram53_run0 : Option (Grid 12) := box27702_1_gram53_run0Rows.map Grid.ofRows
private theorem box27702_1_gram53_run0_eq : (box27702_1_gram49_right.bind (run row27702Orientation.signs 17 0x9083608380b4b490908380b45341a1b5618464b361b3849384b154b143b1b041b031)) = box27702_1_gram53_run0 := by decide +kernel

private theorem box27702_1_gram53_run : box27702_1_gram49_right.bind (run row27702Orientation.signs 17 0x9083608380b4b490908380b45341a1b5618464b361b3849384b154b143b1b041b031) = box27702_1_gram53_run0 :=
  box27702_1_gram53_run0_eq

private def box27702_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram53_run0 0 0 3 11 (-112828717967505) false).map Grid.toRows)
private def box27702_1_gram53_left : Option (Grid 12) := box27702_1_gram53_leftRows.map Grid.ofRows
private theorem box27702_1_gram53_left_eq : splitChild? row27702Orientation.signs box27702_1_gram53_run0 0 0 3 11 (-112828717967505) false = box27702_1_gram53_left := by decide +kernel

private def box27702_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram53_run0 0 0 3 11 (-112828717967505) true).map Grid.toRows)
private def box27702_1_gram53_right : Option (Grid 12) := box27702_1_gram53_rightRows.map Grid.ofRows
private theorem box27702_1_gram53_right_eq : splitChild? row27702Orientation.signs box27702_1_gram53_run0 0 0 3 11 (-112828717967505) true = box27702_1_gram53_right := by decide +kernel

private def box27702_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram53_left.bind (run row27702Orientation.signs 8 0xb062b21060b921b661b3b06360b2b031))).map Grid.toRows)
private def box27702_1_gram54_run0 : Option (Grid 12) := box27702_1_gram54_run0Rows.map Grid.ofRows
private theorem box27702_1_gram54_run0_eq : (box27702_1_gram53_left.bind (run row27702Orientation.signs 8 0xb062b21060b921b661b3b06360b2b031)) = box27702_1_gram54_run0 := by decide +kernel

private theorem box27702_1_gram54_run : box27702_1_gram53_left.bind (run row27702Orientation.signs 8 0xb062b21060b921b661b3b06360b2b031) = box27702_1_gram54_run0 :=
  box27702_1_gram54_run0_eq

def box27702_1_gram54 : Tree 12 := .close 8 0xb062b21060b921b661b3b06360b2b031
private theorem box27702_1_gram54_checked : box27702_1_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram54_run (by decide +kernel)

private def box27702_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram53_right.bind (run row27702Orientation.signs 25 0xa274a472a2b142b02190a4b842a792b684939083b263a2b1b26121902160321063b9a4b8618498b386b364b391b3ba532160))).map Grid.toRows)
private def box27702_1_gram55_run0 : Option (Grid 12) := box27702_1_gram55_run0Rows.map Grid.ofRows
private theorem box27702_1_gram55_run0_eq : (box27702_1_gram53_right.bind (run row27702Orientation.signs 25 0xa274a472a2b142b02190a4b842a792b684939083b263a2b1b26121902160321063b9a4b8618498b386b364b391b3ba532160)) = box27702_1_gram55_run0 := by decide +kernel

private theorem box27702_1_gram55_run : box27702_1_gram53_right.bind (run row27702Orientation.signs 25 0xa274a472a2b142b02190a4b842a792b684939083b263a2b1b26121902160321063b9a4b8618498b386b364b391b3ba532160) = box27702_1_gram55_run0 :=
  box27702_1_gram55_run0_eq

def box27702_1_gram55 : Tree 12 := .close 25 0xa274a472a2b142b02190a4b842a792b684939083b263a2b1b26121902160321063b9a4b8618498b386b364b391b3ba532160
private theorem box27702_1_gram55_checked : box27702_1_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram55_run (by decide +kernel)

def box27702_1_gram53 : Tree 12 := .split 17 0x9083608380b4b490908380b45341a1b5618464b361b3849384b154b143b1b041b031 3 11 (-112828717967505) box27702_1_gram54 box27702_1_gram55
private theorem box27702_1_gram53_checked : box27702_1_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram49_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram53_run box27702_1_gram53_left_eq box27702_1_gram53_right_eq box27702_1_gram54_checked box27702_1_gram55_checked

def box27702_1_gram49 : Tree 12 := .split 6 0x86b963b9a3b8a1b598b3ba53 1 11 (93584916454295) box27702_1_gram50 box27702_1_gram53
private theorem box27702_1_gram49_checked : box27702_1_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram49_run box27702_1_gram49_left_eq box27702_1_gram49_right_eq box27702_1_gram50_checked box27702_1_gram53_checked

private def box27702_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram48_right.bind (run row27702Orientation.signs 3 0x86b363b998b3))).map Grid.toRows)
private def box27702_1_gram56_run0 : Option (Grid 12) := box27702_1_gram56_run0Rows.map Grid.ofRows
private theorem box27702_1_gram56_run0_eq : (box27702_1_gram48_right.bind (run row27702Orientation.signs 3 0x86b363b998b3)) = box27702_1_gram56_run0 := by decide +kernel

private theorem box27702_1_gram56_run : box27702_1_gram48_right.bind (run row27702Orientation.signs 3 0x86b363b998b3) = box27702_1_gram56_run0 :=
  box27702_1_gram56_run0_eq

private def box27702_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram56_run0 0 0 1 11 (93584916454295) false).map Grid.toRows)
private def box27702_1_gram56_left : Option (Grid 12) := box27702_1_gram56_leftRows.map Grid.ofRows
private theorem box27702_1_gram56_left_eq : splitChild? row27702Orientation.signs box27702_1_gram56_run0 0 0 1 11 (93584916454295) false = box27702_1_gram56_left := by decide +kernel

private def box27702_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram56_run0 0 0 1 11 (93584916454295) true).map Grid.toRows)
private def box27702_1_gram56_right : Option (Grid 12) := box27702_1_gram56_rightRows.map Grid.ofRows
private theorem box27702_1_gram56_right_eq : splitChild? row27702Orientation.signs box27702_1_gram56_run0 0 0 1 11 (93584916454295) true = box27702_1_gram56_right := by decide +kernel

private def box27702_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram56_left.bind (run row27702Orientation.signs 32 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263ba32a4b1a2b1ba818261326121303210a3b8a1b5ba85b263613285b13261213032108163326121b061b38563b263b26121b0823061b565b353b143b180b1b031))).map Grid.toRows)
private def box27702_1_gram57_run0 : Option (Grid 12) := box27702_1_gram57_run0Rows.map Grid.ofRows
private theorem box27702_1_gram57_run0_eq : (box27702_1_gram56_left.bind (run row27702Orientation.signs 32 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263ba32a4b1a2b1ba818261326121303210a3b8a1b5ba85b263613285b13261213032108163326121b061b38563b263b26121b0823061b565b353b143b180b1b031)) = box27702_1_gram57_run0 := by decide +kernel

private def box27702_1_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram57_run0.bind (run row27702Orientation.signs 18 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263))).map Grid.toRows)
private def box27702_1_gram57_run32 : Option (Grid 12) := box27702_1_gram57_run32Rows.map Grid.ofRows
private theorem box27702_1_gram57_run32_eq : (box27702_1_gram57_run0.bind (run row27702Orientation.signs 18 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263)) = box27702_1_gram57_run32 := by decide +kernel

private theorem box27702_1_gram57_run : box27702_1_gram56_left.bind (run row27702Orientation.signs 50 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263ba32a4b1a2b1ba818261326121303210a3b8a1b5ba85b263613285b13261213032108163326121b061b38563b263b26121b0823061b565b353b143b180b1b031) = box27702_1_gram57_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263ba32a4b1a2b1ba818261326121303210a3b8a1b5ba85b263613285b13261213032108163326121b061b38563b263b26121b0823061b565b353b143b180b1b031 box27702_1_gram57_run0_eq (box27702_1_gram57_run32_eq)

def box27702_1_gram57 : Tree 12 := .close 50 0x21a8a1b4ba848493a472ba32a4b1a2b182b142b1ba21432121303210a3b842a7a1b5b263ba32a4b1a2b1ba818261326121303210a3b8a1b5ba85b263613285b13261213032108163326121b061b38563b263b26121b0823061b565b353b143b180b1b031
private theorem box27702_1_gram57_checked : box27702_1_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram57_run (by decide +kernel)

private def box27702_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram56_right.bind (run row27702Orientation.signs 9 0x65b35341a1b5849384b154b143b1ba81b041))).map Grid.toRows)
private def box27702_1_gram58_run0 : Option (Grid 12) := box27702_1_gram58_run0Rows.map Grid.ofRows
private theorem box27702_1_gram58_run0_eq : (box27702_1_gram56_right.bind (run row27702Orientation.signs 9 0x65b35341a1b5849384b154b143b1ba81b041)) = box27702_1_gram58_run0 := by decide +kernel

private theorem box27702_1_gram58_run : box27702_1_gram56_right.bind (run row27702Orientation.signs 9 0x65b35341a1b5849384b154b143b1ba81b041) = box27702_1_gram58_run0 :=
  box27702_1_gram58_run0_eq

private def box27702_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram58_run0 0 0 3 11 (-92451376415311) false).map Grid.toRows)
private def box27702_1_gram58_left : Option (Grid 12) := box27702_1_gram58_leftRows.map Grid.ofRows
private theorem box27702_1_gram58_left_eq : splitChild? row27702Orientation.signs box27702_1_gram58_run0 0 0 3 11 (-92451376415311) false = box27702_1_gram58_left := by decide +kernel

private def box27702_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram58_run0 0 0 3 11 (-92451376415311) true).map Grid.toRows)
private def box27702_1_gram58_right : Option (Grid 12) := box27702_1_gram58_rightRows.map Grid.ofRows
private theorem box27702_1_gram58_right_eq : splitChild? row27702Orientation.signs box27702_1_gram58_run0 0 0 3 11 (-92451376415311) true = box27702_1_gram58_right := by decide +kernel

private def box27702_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b1b49021909140321032b9a4b892b6ba85849390838563b263809140312160914086b963b961b598b365b391b361b39053605343b150b1b031))).map Grid.toRows)
private def box27702_1_gram59_run0 : Option (Grid 12) := box27702_1_gram59_run0Rows.map Grid.ofRows
private theorem box27702_1_gram59_run0_eq : (box27702_1_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b1b49021909140321032b9a4b892b6ba85849390838563b263809140312160914086b963b961b598b365b391b361b39053605343b150b1b031)) = box27702_1_gram59_run0 := by decide +kernel

private theorem box27702_1_gram59_run : box27702_1_gram58_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a2b1b49021909140321032b9a4b892b6ba85849390838563b263809140312160914086b963b961b598b365b391b361b39053605343b150b1b031) = box27702_1_gram59_run0 :=
  box27702_1_gram59_run0_eq

def box27702_1_gram59 : Tree 12 := .close 32 0xb42042a7b263a2b1b49021909140321032b9a4b892b6ba85849390838563b263809140312160914086b963b961b598b365b391b361b39053605343b150b1b031
private theorem box27702_1_gram59_checked : box27702_1_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram59_run (by decide +kernel)

private def box27702_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram58_right.bind (run row27702Orientation.signs 31 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba858563a2b1ba81b26142b021b063b9a4b861b5ba8598b386b365b391b381b361b38563b26353b1b031))).map Grid.toRows)
private def box27702_1_gram60_run0 : Option (Grid 12) := box27702_1_gram60_run0Rows.map Grid.ofRows
private theorem box27702_1_gram60_run0_eq : (box27702_1_gram58_right.bind (run row27702Orientation.signs 31 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba858563a2b1ba81b26142b021b063b9a4b861b5ba8598b386b365b391b381b361b38563b26353b1b031)) = box27702_1_gram60_run0 := by decide +kernel

private theorem box27702_1_gram60_run : box27702_1_gram58_right.bind (run row27702Orientation.signs 31 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba858563a2b1ba81b26142b021b063b9a4b861b5ba8598b386b365b391b381b361b38563b26353b1b031) = box27702_1_gram60_run0 :=
  box27702_1_gram60_run0_eq

def box27702_1_gram60 : Tree 12 := .close 31 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba858563a2b1ba81b26142b021b063b9a4b861b5ba8598b386b365b391b381b361b38563b26353b1b031
private theorem box27702_1_gram60_checked : box27702_1_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram60_run (by decide +kernel)

def box27702_1_gram58 : Tree 12 := .split 9 0x65b35341a1b5849384b154b143b1ba81b041 3 11 (-92451376415311) box27702_1_gram59 box27702_1_gram60
private theorem box27702_1_gram58_checked : box27702_1_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram58_run box27702_1_gram58_left_eq box27702_1_gram58_right_eq box27702_1_gram59_checked box27702_1_gram60_checked

def box27702_1_gram56 : Tree 12 := .split 3 0x86b363b998b3 1 11 (93584916454295) box27702_1_gram57 box27702_1_gram58
private theorem box27702_1_gram56_checked : box27702_1_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram56_run box27702_1_gram56_left_eq box27702_1_gram56_right_eq box27702_1_gram57_checked box27702_1_gram58_checked

def box27702_1_gram48 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-102640047191408) box27702_1_gram49 box27702_1_gram56
private theorem box27702_1_gram48_checked : box27702_1_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram40_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram48_run box27702_1_gram48_left_eq box27702_1_gram48_right_eq box27702_1_gram49_checked box27702_1_gram56_checked

def box27702_1_gram40 : Tree 12 := .split 2 0xa3b8ba53 1 11 (82312890422201) box27702_1_gram41 box27702_1_gram48
private theorem box27702_1_gram40_checked : box27702_1_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram39_left = true :=
  Tree.checkToFrom_split_eq box27702_1_gram40_run box27702_1_gram40_left_eq box27702_1_gram40_right_eq box27702_1_gram41_checked box27702_1_gram48_checked

private def box27702_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram39_right.bind (run row27702Orientation.signs 7 0xb38663b9b38686b363b943b9b386))).map Grid.toRows)
private def box27702_1_gram61_run0 : Option (Grid 12) := box27702_1_gram61_run0Rows.map Grid.ofRows
private theorem box27702_1_gram61_run0_eq : (box27702_1_gram39_right.bind (run row27702Orientation.signs 7 0xb38663b9b38686b363b943b9b386)) = box27702_1_gram61_run0 := by decide +kernel

private theorem box27702_1_gram61_run : box27702_1_gram39_right.bind (run row27702Orientation.signs 7 0xb38663b9b38686b363b943b9b386) = box27702_1_gram61_run0 :=
  box27702_1_gram61_run0_eq

private def box27702_1_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram61_run0 0 0 1 11 (82312890422201) false).map Grid.toRows)
private def box27702_1_gram61_left : Option (Grid 12) := box27702_1_gram61_leftRows.map Grid.ofRows
private theorem box27702_1_gram61_left_eq : splitChild? row27702Orientation.signs box27702_1_gram61_run0 0 0 1 11 (82312890422201) false = box27702_1_gram61_left := by decide +kernel

private def box27702_1_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram61_run0 0 0 1 11 (82312890422201) true).map Grid.toRows)
private def box27702_1_gram61_right : Option (Grid 12) := box27702_1_gram61_rightRows.map Grid.ofRows
private theorem box27702_1_gram61_right_eq : splitChild? row27702Orientation.signs box27702_1_gram61_run0 0 0 1 11 (82312890422201) true = box27702_1_gram61_right := by decide +kernel

private def box27702_1_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram61_left.bind (run row27702Orientation.signs 10 0xb162613232102130321061b832b621b0b210b031))).map Grid.toRows)
private def box27702_1_gram62_run0 : Option (Grid 12) := box27702_1_gram62_run0Rows.map Grid.ofRows
private theorem box27702_1_gram62_run0_eq : (box27702_1_gram61_left.bind (run row27702Orientation.signs 10 0xb162613232102130321061b832b621b0b210b031)) = box27702_1_gram62_run0 := by decide +kernel

private theorem box27702_1_gram62_run : box27702_1_gram61_left.bind (run row27702Orientation.signs 10 0xb162613232102130321061b832b621b0b210b031) = box27702_1_gram62_run0 :=
  box27702_1_gram62_run0_eq

def box27702_1_gram62 : Tree 12 := .close 10 0xb162613232102130321061b832b621b0b210b031
private theorem box27702_1_gram62_checked : box27702_1_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram61_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram62_run (by decide +kernel)

private def box27702_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram61_right.bind (run row27702Orientation.signs 19 0x321021b061b565b3b2635341321054b1526121b0549050b1b031a1b561b565b343b1ba81b041))).map Grid.toRows)
private def box27702_1_gram63_run0 : Option (Grid 12) := box27702_1_gram63_run0Rows.map Grid.ofRows
private theorem box27702_1_gram63_run0_eq : (box27702_1_gram61_right.bind (run row27702Orientation.signs 19 0x321021b061b565b3b2635341321054b1526121b0549050b1b031a1b561b565b343b1ba81b041)) = box27702_1_gram63_run0 := by decide +kernel

private theorem box27702_1_gram63_run : box27702_1_gram61_right.bind (run row27702Orientation.signs 19 0x321021b061b565b3b2635341321054b1526121b0549050b1b031a1b561b565b343b1ba81b041) = box27702_1_gram63_run0 :=
  box27702_1_gram63_run0_eq

private def box27702_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram63_run0 0 0 3 11 (-63272823886255) false).map Grid.toRows)
private def box27702_1_gram63_left : Option (Grid 12) := box27702_1_gram63_leftRows.map Grid.ofRows
private theorem box27702_1_gram63_left_eq : splitChild? row27702Orientation.signs box27702_1_gram63_run0 0 0 3 11 (-63272823886255) false = box27702_1_gram63_left := by decide +kernel

private def box27702_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_1_gram63_run0 0 0 3 11 (-63272823886255) true).map Grid.toRows)
private def box27702_1_gram63_right : Option (Grid 12) := box27702_1_gram63_rightRows.map Grid.ofRows
private theorem box27702_1_gram63_right_eq : splitChild? row27702Orientation.signs box27702_1_gram63_run0 0 0 3 11 (-63272823886255) true = box27702_1_gram63_right := by decide +kernel

private def box27702_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram63_left.bind (run row27702Orientation.signs 32 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132a281536182613261ba212130321065b3b26381636132a2b15361326121303210ba8586b365b361b38563b263326121b063b961b882b681b361b3b26353b1b031))).map Grid.toRows)
private def box27702_1_gram64_run0 : Option (Grid 12) := box27702_1_gram64_run0Rows.map Grid.ofRows
private theorem box27702_1_gram64_run0_eq : (box27702_1_gram63_left.bind (run row27702Orientation.signs 32 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132a281536182613261ba212130321065b3b26381636132a2b15361326121303210ba8586b365b361b38563b263326121b063b961b882b681b361b3b26353b1b031)) = box27702_1_gram64_run0 := by decide +kernel

private def box27702_1_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram64_run0.bind (run row27702Orientation.signs 23 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132))).map Grid.toRows)
private def box27702_1_gram64_run32 : Option (Grid 12) := box27702_1_gram64_run32Rows.map Grid.ofRows
private theorem box27702_1_gram64_run32_eq : (box27702_1_gram64_run0.bind (run row27702Orientation.signs 23 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132)) = box27702_1_gram64_run32 := by decide +kernel

private theorem box27702_1_gram64_run : box27702_1_gram63_left.bind (run row27702Orientation.signs 55 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132a281536182613261ba212130321065b3b26381636132a2b15361326121303210ba8586b365b361b38563b263326121b063b961b882b681b361b3b26353b1b031) = box27702_1_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132a281536182613261ba212130321065b3b26381636132a2b15361326121303210ba8586b365b361b38563b263326121b063b961b882b681b361b3b26353b1b031 box27702_1_gram64_run0_eq (box27702_1_gram64_run32_eq)

def box27702_1_gram64 : Tree 12 := .close 55 0xa263a653a382a352a63282a1a681a28153618261326121303210a3b852a8a1b5ba8565b3856352638163a1826132a281536182613261ba212130321065b3b26381636132a2b15361326121303210ba8586b365b361b38563b263326121b063b961b882b681b361b3b26353b1b031
private theorem box27702_1_gram64_checked : box27702_1_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram63_left = true :=
  Tree.checkToFrom_close_eq box27702_1_gram64_run (by decide +kernel)

private def box27702_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_1_gram63_right.bind (run row27702Orientation.signs 15 0xb36232612130b210321063b861b8b39898b381b361b321b3b26332b1b031))).map Grid.toRows)
private def box27702_1_gram65_run0 : Option (Grid 12) := box27702_1_gram65_run0Rows.map Grid.ofRows
private theorem box27702_1_gram65_run0_eq : (box27702_1_gram63_right.bind (run row27702Orientation.signs 15 0xb36232612130b210321063b861b8b39898b381b361b321b3b26332b1b031)) = box27702_1_gram65_run0 := by decide +kernel

private theorem box27702_1_gram65_run : box27702_1_gram63_right.bind (run row27702Orientation.signs 15 0xb36232612130b210321063b861b8b39898b381b361b321b3b26332b1b031) = box27702_1_gram65_run0 :=
  box27702_1_gram65_run0_eq

def box27702_1_gram65 : Tree 12 := .close 15 0xb36232612130b210321063b861b8b39898b381b361b321b3b26332b1b031
private theorem box27702_1_gram65_checked : box27702_1_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram63_right = true :=
  Tree.checkToFrom_close_eq box27702_1_gram65_run (by decide +kernel)

def box27702_1_gram63 : Tree 12 := .split 19 0x321021b061b565b3b2635341321054b1526121b0549050b1b031a1b561b565b343b1ba81b041 3 11 (-63272823886255) box27702_1_gram64 box27702_1_gram65
private theorem box27702_1_gram63_checked : box27702_1_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram61_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram63_run box27702_1_gram63_left_eq box27702_1_gram63_right_eq box27702_1_gram64_checked box27702_1_gram65_checked

def box27702_1_gram61 : Tree 12 := .split 7 0xb38663b9b38686b363b943b9b386 1 11 (82312890422201) box27702_1_gram62 box27702_1_gram63
private theorem box27702_1_gram61_checked : box27702_1_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram39_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram61_run box27702_1_gram61_left_eq box27702_1_gram61_right_eq box27702_1_gram62_checked box27702_1_gram63_checked

def box27702_1_gram39 : Tree 12 := .split 1 0xb041 3 11 (-82262705639214) box27702_1_gram40 box27702_1_gram61
private theorem box27702_1_gram39_checked : box27702_1_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram39_run box27702_1_gram39_left_eq box27702_1_gram39_right_eq box27702_1_gram40_checked box27702_1_gram61_checked

def box27702_1_gram31 : Tree 12 := .split 2 0x43b9b093 1 11 (59768838358014) box27702_1_gram32 box27702_1_gram39
theorem box27702_1_gram31_checked : box27702_1_gram31.checkToFrom row27702Orientation.signs (fun _ => false) box27702_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_1_gram31_run box27702_1_gram31_left_eq box27702_1_gram31_right_eq box27702_1_gram32_checked box27702_1_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
