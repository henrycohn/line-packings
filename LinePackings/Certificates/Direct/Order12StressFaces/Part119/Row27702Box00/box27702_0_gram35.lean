module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

/-! # Gram checks for row 27702 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093))).map Grid.toRows)
private def box27702_0_gram35_run0 : Option (Grid 12) := box27702_0_gram35_run0Rows.map Grid.ofRows
private theorem box27702_0_gram35_run0_eq : (box27702_0_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093)) = box27702_0_gram35_run0 := by decide +kernel

private theorem box27702_0_gram35_run : box27702_0_gram1_right.bind (run row27702Orientation.signs 2 0x43b9b093) = box27702_0_gram35_run0 :=
  box27702_0_gram35_run0_eq

private def box27702_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram35_run0 0 0 1 11 (59132926461447) false).map Grid.toRows)
private def box27702_0_gram35_left : Option (Grid 12) := box27702_0_gram35_leftRows.map Grid.ofRows
private theorem box27702_0_gram35_left_eq : splitChild? row27702Orientation.signs box27702_0_gram35_run0 0 0 1 11 (59132926461447) false = box27702_0_gram35_left := by decide +kernel

private def box27702_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram35_run0 0 0 1 11 (59132926461447) true).map Grid.toRows)
private def box27702_0_gram35_right : Option (Grid 12) := box27702_0_gram35_rightRows.map Grid.ofRows
private theorem box27702_0_gram35_right_eq : splitChild? row27702Orientation.signs box27702_0_gram35_run0 0 0 1 11 (59132926461447) true = box27702_0_gram35_right := by decide +kernel

private theorem box27702_0_gram36_run : box27702_0_gram35_left.bind (run row27702Orientation.signs 0 0x0) = box27702_0_gram35_left :=
  run_from_zero row27702Orientation.signs 0 box27702_0_gram35_left

private def box27702_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram35_left 0 0 3 11 (-81613625512500) false).map Grid.toRows)
private def box27702_0_gram36_left : Option (Grid 12) := box27702_0_gram36_leftRows.map Grid.ofRows
private theorem box27702_0_gram36_left_eq : splitChild? row27702Orientation.signs box27702_0_gram35_left 0 0 3 11 (-81613625512500) false = box27702_0_gram36_left := by decide +kernel

private def box27702_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram35_left 0 0 3 11 (-81613625512500) true).map Grid.toRows)
private def box27702_0_gram36_right : Option (Grid 12) := box27702_0_gram36_rightRows.map Grid.ofRows
private theorem box27702_0_gram36_right_eq : splitChild? row27702Orientation.signs box27702_0_gram35_left 0 0 3 11 (-81613625512500) true = box27702_0_gram36_right := by decide +kernel

private def box27702_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram36_left.bind (run row27702Orientation.signs 5 0x63b991b898b3b04343b1))).map Grid.toRows)
private def box27702_0_gram37_run0 : Option (Grid 12) := box27702_0_gram37_run0Rows.map Grid.ofRows
private theorem box27702_0_gram37_run0_eq : (box27702_0_gram36_left.bind (run row27702Orientation.signs 5 0x63b991b898b3b04343b1)) = box27702_0_gram37_run0 := by decide +kernel

private theorem box27702_0_gram37_run : box27702_0_gram36_left.bind (run row27702Orientation.signs 5 0x63b991b898b3b04343b1) = box27702_0_gram37_run0 :=
  box27702_0_gram37_run0_eq

private def box27702_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram37_run0 0 0 1 11 (36371402267678) false).map Grid.toRows)
private def box27702_0_gram37_left : Option (Grid 12) := box27702_0_gram37_leftRows.map Grid.ofRows
private theorem box27702_0_gram37_left_eq : splitChild? row27702Orientation.signs box27702_0_gram37_run0 0 0 1 11 (36371402267678) false = box27702_0_gram37_left := by decide +kernel

private def box27702_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram37_run0 0 0 1 11 (36371402267678) true).map Grid.toRows)
private def box27702_0_gram37_right : Option (Grid 12) := box27702_0_gram37_rightRows.map Grid.ofRows
private theorem box27702_0_gram37_right_eq : splitChild? row27702Orientation.signs box27702_0_gram37_run0 0 0 1 11 (36371402267678) true = box27702_0_gram37_right := by decide +kernel

private def box27702_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram37_left.bind (run row27702Orientation.signs 20 0x21b6216361b2613232b1b26121306120321032b6609461b3403121b0b210619464b3914343b1b031))).map Grid.toRows)
private def box27702_0_gram38_run0 : Option (Grid 12) := box27702_0_gram38_run0Rows.map Grid.ofRows
private theorem box27702_0_gram38_run0_eq : (box27702_0_gram37_left.bind (run row27702Orientation.signs 20 0x21b6216361b2613232b1b26121306120321032b6609461b3403121b0b210619464b3914343b1b031)) = box27702_0_gram38_run0 := by decide +kernel

private theorem box27702_0_gram38_run : box27702_0_gram37_left.bind (run row27702Orientation.signs 20 0x21b6216361b2613232b1b26121306120321032b6609461b3403121b0b210619464b3914343b1b031) = box27702_0_gram38_run0 :=
  box27702_0_gram38_run0_eq

def box27702_0_gram38 : Tree 12 := .close 20 0x21b6216361b2613232b1b26121306120321032b6609461b3403121b0b210619464b3914343b1b031
private theorem box27702_0_gram38_checked : box27702_0_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram38_run (by decide +kernel)

private def box27702_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram37_right.bind (run row27702Orientation.signs 3 0x321021b0b031))).map Grid.toRows)
private def box27702_0_gram39_run0 : Option (Grid 12) := box27702_0_gram39_run0Rows.map Grid.ofRows
private theorem box27702_0_gram39_run0_eq : (box27702_0_gram37_right.bind (run row27702Orientation.signs 3 0x321021b0b031)) = box27702_0_gram39_run0 := by decide +kernel

private theorem box27702_0_gram39_run : box27702_0_gram37_right.bind (run row27702Orientation.signs 3 0x321021b0b031) = box27702_0_gram39_run0 :=
  box27702_0_gram39_run0_eq

private def box27702_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram39_run0 0 0 3 11 (-102037574434658) false).map Grid.toRows)
private def box27702_0_gram39_left : Option (Grid 12) := box27702_0_gram39_leftRows.map Grid.ofRows
private theorem box27702_0_gram39_left_eq : splitChild? row27702Orientation.signs box27702_0_gram39_run0 0 0 3 11 (-102037574434658) false = box27702_0_gram39_left := by decide +kernel

private def box27702_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram39_run0 0 0 3 11 (-102037574434658) true).map Grid.toRows)
private def box27702_0_gram39_right : Option (Grid 12) := box27702_0_gram39_rightRows.map Grid.ofRows
private theorem box27702_0_gram39_right_eq : splitChild? row27702Orientation.signs box27702_0_gram39_run0 0 0 3 11 (-102037574434658) true = box27702_0_gram39_right := by decide +kernel

private def box27702_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram39_left.bind (run row27702Orientation.signs 32 0xa274a4b3a2b343b2a472ba32a2b142b1b261326121303210a1b842a7ba85a2b3b263613285b1326121b03210a4b361b38593819361938563b26321b063b9a3b898b365b391b3ba53b031))).map Grid.toRows)
private def box27702_0_gram40_run0 : Option (Grid 12) := box27702_0_gram40_run0Rows.map Grid.ofRows
private theorem box27702_0_gram40_run0_eq : (box27702_0_gram39_left.bind (run row27702Orientation.signs 32 0xa274a4b3a2b343b2a472ba32a2b142b1b261326121303210a1b842a7ba85a2b3b263613285b1326121b03210a4b361b38593819361938563b26321b063b9a3b898b365b391b3ba53b031)) = box27702_0_gram40_run0 := by decide +kernel

private def box27702_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram40_run0.bind (run row27702Orientation.signs 5 0xa274a4b3a2b343b2a472))).map Grid.toRows)
private def box27702_0_gram40_run32 : Option (Grid 12) := box27702_0_gram40_run32Rows.map Grid.ofRows
private theorem box27702_0_gram40_run32_eq : (box27702_0_gram40_run0.bind (run row27702Orientation.signs 5 0xa274a4b3a2b343b2a472)) = box27702_0_gram40_run32 := by decide +kernel

private theorem box27702_0_gram40_run : box27702_0_gram39_left.bind (run row27702Orientation.signs 37 0xa274a4b3a2b343b2a472ba32a2b142b1b261326121303210a1b842a7ba85a2b3b263613285b1326121b03210a4b361b38593819361938563b26321b063b9a3b898b365b391b3ba53b031) = box27702_0_gram40_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xa274a4b3a2b343b2a472ba32a2b142b1b261326121303210a1b842a7ba85a2b3b263613285b1326121b03210a4b361b38593819361938563b26321b063b9a3b898b365b391b3ba53b031 box27702_0_gram40_run0_eq (box27702_0_gram40_run32_eq)

def box27702_0_gram40 : Tree 12 := .close 37 0xa274a4b3a2b343b2a472ba32a2b142b1b261326121303210a1b842a7ba85a2b3b263613285b1326121b03210a4b361b38593819361938563b26321b063b9a3b898b365b391b3ba53b031
private theorem box27702_0_gram40_checked : box27702_0_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram40_run (by decide +kernel)

private def box27702_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram39_right.bind (run row27702Orientation.signs 12 0xb162613232b1b210321063b9619464b391b321b3b263b031))).map Grid.toRows)
private def box27702_0_gram41_run0 : Option (Grid 12) := box27702_0_gram41_run0Rows.map Grid.ofRows
private theorem box27702_0_gram41_run0_eq : (box27702_0_gram39_right.bind (run row27702Orientation.signs 12 0xb162613232b1b210321063b9619464b391b321b3b263b031)) = box27702_0_gram41_run0 := by decide +kernel

private theorem box27702_0_gram41_run : box27702_0_gram39_right.bind (run row27702Orientation.signs 12 0xb162613232b1b210321063b9619464b391b321b3b263b031) = box27702_0_gram41_run0 :=
  box27702_0_gram41_run0_eq

def box27702_0_gram41 : Tree 12 := .close 12 0xb162613232b1b210321063b9619464b391b321b3b263b031
private theorem box27702_0_gram41_checked : box27702_0_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram41_run (by decide +kernel)

def box27702_0_gram39 : Tree 12 := .split 3 0x321021b0b031 3 11 (-102037574434658) box27702_0_gram40 box27702_0_gram41
private theorem box27702_0_gram39_checked : box27702_0_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram39_run box27702_0_gram39_left_eq box27702_0_gram39_right_eq box27702_0_gram40_checked box27702_0_gram41_checked

def box27702_0_gram37 : Tree 12 := .split 5 0x63b991b898b3b04343b1 1 11 (36371402267678) box27702_0_gram38 box27702_0_gram39
private theorem box27702_0_gram37_checked : box27702_0_gram37.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram36_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram37_run box27702_0_gram37_left_eq box27702_0_gram37_right_eq box27702_0_gram38_checked box27702_0_gram39_checked

private def box27702_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram36_right.bind (run row27702Orientation.signs 11 0x321032b621b6619464b39143b341b21043b9b04343b1))).map Grid.toRows)
private def box27702_0_gram42_run0 : Option (Grid 12) := box27702_0_gram42_run0Rows.map Grid.ofRows
private theorem box27702_0_gram42_run0_eq : (box27702_0_gram36_right.bind (run row27702Orientation.signs 11 0x321032b621b6619464b39143b341b21043b9b04343b1)) = box27702_0_gram42_run0 := by decide +kernel

private theorem box27702_0_gram42_run : box27702_0_gram36_right.bind (run row27702Orientation.signs 11 0x321032b621b6619464b39143b341b21043b9b04343b1) = box27702_0_gram42_run0 :=
  box27702_0_gram42_run0_eq

def box27702_0_gram42 : Tree 12 := .close 11 0x321032b621b6619464b39143b341b21043b9b04343b1
private theorem box27702_0_gram42_checked : box27702_0_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram42_run (by decide +kernel)

def box27702_0_gram36 : Tree 12 := .split 0 0x0 3 11 (-81613625512500) box27702_0_gram37 box27702_0_gram42
private theorem box27702_0_gram36_checked : box27702_0_gram36.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram36_run box27702_0_gram36_left_eq box27702_0_gram36_right_eq box27702_0_gram37_checked box27702_0_gram42_checked

private def box27702_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram35_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_0_gram43_run0 : Option (Grid 12) := box27702_0_gram43_run0Rows.map Grid.ofRows
private theorem box27702_0_gram43_run0_eq : (box27702_0_gram35_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_0_gram43_run0 := by decide +kernel

private theorem box27702_0_gram43_run : box27702_0_gram35_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_0_gram43_run0 :=
  box27702_0_gram43_run0_eq

private def box27702_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram43_run0 0 0 3 11 (-81613625512500) false).map Grid.toRows)
private def box27702_0_gram43_left : Option (Grid 12) := box27702_0_gram43_leftRows.map Grid.ofRows
private theorem box27702_0_gram43_left_eq : splitChild? row27702Orientation.signs box27702_0_gram43_run0 0 0 3 11 (-81613625512500) false = box27702_0_gram43_left := by decide +kernel

private def box27702_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram43_run0 0 0 3 11 (-81613625512500) true).map Grid.toRows)
private def box27702_0_gram43_right : Option (Grid 12) := box27702_0_gram43_rightRows.map Grid.ofRows
private theorem box27702_0_gram43_right_eq : splitChild? row27702Orientation.signs box27702_0_gram43_run0 0 0 3 11 (-81613625512500) true = box27702_0_gram43_right := by decide +kernel

private def box27702_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram43_left.bind (run row27702Orientation.signs 4 0x63b9a3b8a1b5ba53))).map Grid.toRows)
private def box27702_0_gram44_run0 : Option (Grid 12) := box27702_0_gram44_run0Rows.map Grid.ofRows
private theorem box27702_0_gram44_run0_eq : (box27702_0_gram43_left.bind (run row27702Orientation.signs 4 0x63b9a3b8a1b5ba53)) = box27702_0_gram44_run0 := by decide +kernel

private theorem box27702_0_gram44_run : box27702_0_gram43_left.bind (run row27702Orientation.signs 4 0x63b9a3b8a1b5ba53) = box27702_0_gram44_run0 :=
  box27702_0_gram44_run0_eq

private def box27702_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram44_run0 0 0 1 11 (81894450655215) false).map Grid.toRows)
private def box27702_0_gram44_left : Option (Grid 12) := box27702_0_gram44_leftRows.map Grid.ofRows
private theorem box27702_0_gram44_left_eq : splitChild? row27702Orientation.signs box27702_0_gram44_run0 0 0 1 11 (81894450655215) false = box27702_0_gram44_left := by decide +kernel

private def box27702_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram44_run0 0 0 1 11 (81894450655215) true).map Grid.toRows)
private def box27702_0_gram44_right : Option (Grid 12) := box27702_0_gram44_rightRows.map Grid.ofRows
private theorem box27702_0_gram44_right_eq : splitChild? row27702Orientation.signs box27702_0_gram44_run0 0 0 1 11 (81894450655215) true = box27702_0_gram44_right := by decide +kernel

private theorem box27702_0_gram45_run : box27702_0_gram44_left.bind (run row27702Orientation.signs 0 0x0) = box27702_0_gram44_left :=
  run_from_zero row27702Orientation.signs 0 box27702_0_gram44_left

private def box27702_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram44_left 0 0 3 11 (-102037574434658) false).map Grid.toRows)
private def box27702_0_gram45_left : Option (Grid 12) := box27702_0_gram45_leftRows.map Grid.ofRows
private theorem box27702_0_gram45_left_eq : splitChild? row27702Orientation.signs box27702_0_gram44_left 0 0 3 11 (-102037574434658) false = box27702_0_gram45_left := by decide +kernel

private def box27702_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram44_left 0 0 3 11 (-102037574434658) true).map Grid.toRows)
private def box27702_0_gram45_right : Option (Grid 12) := box27702_0_gram45_rightRows.map Grid.ofRows
private theorem box27702_0_gram45_right_eq : splitChild? row27702Orientation.signs box27702_0_gram44_left 0 0 3 11 (-102037574434658) true = box27702_0_gram45_right := by decide +kernel

private def box27702_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram45_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_0_gram46_run0 : Option (Grid 12) := box27702_0_gram46_run0Rows.map Grid.ofRows
private theorem box27702_0_gram46_run0_eq : (box27702_0_gram45_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53)) = box27702_0_gram46_run0 := by decide +kernel

private theorem box27702_0_gram46_run : box27702_0_gram45_left.bind (run row27702Orientation.signs 5 0x61b363b9a3b898b3ba53) = box27702_0_gram46_run0 :=
  box27702_0_gram46_run0_eq

private def box27702_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram46_run0 0 0 1 11 (70513688558331) false).map Grid.toRows)
private def box27702_0_gram46_left : Option (Grid 12) := box27702_0_gram46_leftRows.map Grid.ofRows
private theorem box27702_0_gram46_left_eq : splitChild? row27702Orientation.signs box27702_0_gram46_run0 0 0 1 11 (70513688558331) false = box27702_0_gram46_left := by decide +kernel

private def box27702_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram46_run0 0 0 1 11 (70513688558331) true).map Grid.toRows)
private def box27702_0_gram46_right : Option (Grid 12) := box27702_0_gram46_rightRows.map Grid.ofRows
private theorem box27702_0_gram46_right_eq : splitChild? row27702Orientation.signs box27702_0_gram46_run0 0 0 1 11 (70513688558331) true = box27702_0_gram46_right := by decide +kernel

private def box27702_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram46_left.bind (run row27702Orientation.signs 20 0xb42042a7a253a2b152b1b2615261403121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031))).map Grid.toRows)
private def box27702_0_gram47_run0 : Option (Grid 12) := box27702_0_gram47_run0Rows.map Grid.ofRows
private theorem box27702_0_gram47_run0_eq : (box27702_0_gram46_left.bind (run row27702Orientation.signs 20 0xb42042a7a253a2b152b1b2615261403121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031)) = box27702_0_gram47_run0 := by decide +kernel

private theorem box27702_0_gram47_run : box27702_0_gram46_left.bind (run row27702Orientation.signs 20 0xb42042a7a253a2b152b1b2615261403121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031) = box27702_0_gram47_run0 :=
  box27702_0_gram47_run0_eq

def box27702_0_gram47 : Tree 12 := .close 20 0xb42042a7a253a2b152b1b2615261403121b0a4b8a1b561b565b3a4b38493ba5384b153b143b1b031
private theorem box27702_0_gram47_checked : box27702_0_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram47_run (by decide +kernel)

private def box27702_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram46_right.bind (run row27702Orientation.signs 3 0x809191b3b041))).map Grid.toRows)
private def box27702_0_gram48_run0 : Option (Grid 12) := box27702_0_gram48_run0Rows.map Grid.ofRows
private theorem box27702_0_gram48_run0_eq : (box27702_0_gram46_right.bind (run row27702Orientation.signs 3 0x809191b3b041)) = box27702_0_gram48_run0 := by decide +kernel

private theorem box27702_0_gram48_run : box27702_0_gram46_right.bind (run row27702Orientation.signs 3 0x809191b3b041) = box27702_0_gram48_run0 :=
  box27702_0_gram48_run0_eq

private def box27702_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram48_run0 0 0 3 11 (-112249548895737) false).map Grid.toRows)
private def box27702_0_gram48_left : Option (Grid 12) := box27702_0_gram48_leftRows.map Grid.ofRows
private theorem box27702_0_gram48_left_eq : splitChild? row27702Orientation.signs box27702_0_gram48_run0 0 0 3 11 (-112249548895737) false = box27702_0_gram48_left := by decide +kernel

private def box27702_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram48_run0 0 0 3 11 (-112249548895737) true).map Grid.toRows)
private def box27702_0_gram48_right : Option (Grid 12) := box27702_0_gram48_rightRows.map Grid.ofRows
private theorem box27702_0_gram48_right_eq : splitChild? row27702Orientation.signs box27702_0_gram48_run0 0 0 3 11 (-112249548895737) true = box27702_0_gram48_right := by decide +kernel

private def box27702_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram48_left.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b2633210a4b8ba8585b184b121b085938493b03163b9a3b898b381b3b083ba5343b180b1b031))).map Grid.toRows)
private def box27702_0_gram49_run0 : Option (Grid 12) := box27702_0_gram49_run0Rows.map Grid.ofRows
private theorem box27702_0_gram49_run0_eq : (box27702_0_gram48_left.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b2633210a4b8ba8585b184b121b085938493b03163b9a3b898b381b3b083ba5343b180b1b031)) = box27702_0_gram49_run0 := by decide +kernel

private theorem box27702_0_gram49_run : box27702_0_gram48_left.bind (run row27702Orientation.signs 22 0xb42042a7a2b3b2633210a4b8ba8585b184b121b085938493b03163b9a3b898b381b3b083ba5343b180b1b031) = box27702_0_gram49_run0 :=
  box27702_0_gram49_run0_eq

def box27702_0_gram49 : Tree 12 := .close 22 0xb42042a7a2b3b2633210a4b8ba8585b184b121b085938493b03163b9a3b898b381b3b083ba5343b180b1b031
private theorem box27702_0_gram49_checked : box27702_0_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram49_run (by decide +kernel)

private def box27702_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram48_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031))).map Grid.toRows)
private def box27702_0_gram50_run0 : Option (Grid 12) := box27702_0_gram50_run0Rows.map Grid.ofRows
private theorem box27702_0_gram50_run0_eq : (box27702_0_gram48_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031)) = box27702_0_gram50_run0 := by decide +kernel

private theorem box27702_0_gram50_run : box27702_0_gram48_right.bind (run row27702Orientation.signs 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031) = box27702_0_gram50_run0 :=
  box27702_0_gram50_run0_eq

def box27702_0_gram50 : Tree 12 := .close 12 0xb42042a7a2b1b26121b0a1b561b565b3a4b3ba5353b1b031
private theorem box27702_0_gram50_checked : box27702_0_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram50_run (by decide +kernel)

def box27702_0_gram48 : Tree 12 := .split 3 0x809191b3b041 3 11 (-112249548895737) box27702_0_gram49 box27702_0_gram50
private theorem box27702_0_gram48_checked : box27702_0_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram46_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram48_run box27702_0_gram48_left_eq box27702_0_gram48_right_eq box27702_0_gram49_checked box27702_0_gram50_checked

def box27702_0_gram46 : Tree 12 := .split 5 0x61b363b9a3b898b3ba53 1 11 (70513688558331) box27702_0_gram47 box27702_0_gram48
private theorem box27702_0_gram46_checked : box27702_0_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram46_run box27702_0_gram46_left_eq box27702_0_gram46_right_eq box27702_0_gram47_checked box27702_0_gram48_checked

private def box27702_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram45_right.bind (run row27702Orientation.signs 32 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba8565b385638163ba32613286b185b1a2b15361b261326121303210ba85856381632163a6536132326121b0321065b361b3b26121b063b961b565b361b353b1b031))).map Grid.toRows)
private def box27702_0_gram51_run0 : Option (Grid 12) := box27702_0_gram51_run0Rows.map Grid.ofRows
private theorem box27702_0_gram51_run0_eq : (box27702_0_gram45_right.bind (run row27702Orientation.signs 32 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba8565b385638163ba32613286b185b1a2b15361b261326121303210ba85856381632163a6536132326121b0321065b361b3b26121b063b961b565b361b353b1b031)) = box27702_0_gram51_run0 := by decide +kernel

private def box27702_0_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram51_run0.bind (run row27702Orientation.signs 13 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba85))).map Grid.toRows)
private def box27702_0_gram51_run32 : Option (Grid 12) := box27702_0_gram51_run32Rows.map Grid.ofRows
private theorem box27702_0_gram51_run32_eq : (box27702_0_gram51_run0.bind (run row27702Orientation.signs 13 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba85)) = box27702_0_gram51_run32 := by decide +kernel

private theorem box27702_0_gram51_run : box27702_0_gram45_right.bind (run row27702Orientation.signs 45 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba8565b385638163ba32613286b185b1a2b15361b261326121303210ba85856381632163a6536132326121b0321065b361b3b26121b063b961b565b361b353b1b031) = box27702_0_gram51_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba8565b385638163ba32613286b185b1a2b15361b261326121303210ba85856381632163a6536132326121b0321065b361b3b26121b063b961b565b361b353b1b031 box27702_0_gram51_run0_eq (box27702_0_gram51_run32_eq)

def box27702_0_gram51 : Tree 12 := .close 45 0xa653a3b2a632a2b1ba815361b261326121303210a3b8a1b5ba8565b385638163ba32613286b185b1a2b15361b261326121303210ba85856381632163a6536132326121b0321065b361b3b26121b063b961b565b361b353b1b031
private theorem box27702_0_gram51_checked : box27702_0_gram51.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram51_run (by decide +kernel)

def box27702_0_gram45 : Tree 12 := .split 0 0x0 3 11 (-102037574434658) box27702_0_gram46 box27702_0_gram51
private theorem box27702_0_gram45_checked : box27702_0_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram45_run box27702_0_gram45_left_eq box27702_0_gram45_right_eq box27702_0_gram46_checked box27702_0_gram51_checked

private def box27702_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031))).map Grid.toRows)
private def box27702_0_gram52_run0 : Option (Grid 12) := box27702_0_gram52_run0Rows.map Grid.ofRows
private theorem box27702_0_gram52_run0_eq : (box27702_0_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031)) = box27702_0_gram52_run0 := by decide +kernel

private theorem box27702_0_gram52_run : box27702_0_gram44_right.bind (run row27702Orientation.signs 4 0x549050b1b041b031) = box27702_0_gram52_run0 :=
  box27702_0_gram52_run0_eq

private def box27702_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram52_run0 0 0 3 11 (-102037574434658) false).map Grid.toRows)
private def box27702_0_gram52_left : Option (Grid 12) := box27702_0_gram52_leftRows.map Grid.ofRows
private theorem box27702_0_gram52_left_eq : splitChild? row27702Orientation.signs box27702_0_gram52_run0 0 0 3 11 (-102037574434658) false = box27702_0_gram52_left := by decide +kernel

private def box27702_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram52_run0 0 0 3 11 (-102037574434658) true).map Grid.toRows)
private def box27702_0_gram52_right : Option (Grid 12) := box27702_0_gram52_rightRows.map Grid.ofRows
private theorem box27702_0_gram52_right_eq : splitChild? row27702Orientation.signs box27702_0_gram52_run0 0 0 3 11 (-102037574434658) true = box27702_0_gram52_right := by decide +kernel

private def box27702_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram52_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b898b391b3ba53))).map Grid.toRows)
private def box27702_0_gram53_run0 : Option (Grid 12) := box27702_0_gram53_run0Rows.map Grid.ofRows
private theorem box27702_0_gram53_run0_eq : (box27702_0_gram52_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b898b391b3ba53)) = box27702_0_gram53_run0 := by decide +kernel

private theorem box27702_0_gram53_run : box27702_0_gram52_left.bind (run row27702Orientation.signs 6 0x86b963b9a3b898b391b3ba53) = box27702_0_gram53_run0 :=
  box27702_0_gram53_run0_eq

private def box27702_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram53_run0 0 0 1 11 (93275212752099) false).map Grid.toRows)
private def box27702_0_gram53_left : Option (Grid 12) := box27702_0_gram53_leftRows.map Grid.ofRows
private theorem box27702_0_gram53_left_eq : splitChild? row27702Orientation.signs box27702_0_gram53_run0 0 0 1 11 (93275212752099) false = box27702_0_gram53_left := by decide +kernel

private def box27702_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram53_run0 0 0 1 11 (93275212752099) true).map Grid.toRows)
private def box27702_0_gram53_right : Option (Grid 12) := box27702_0_gram53_rightRows.map Grid.ofRows
private theorem box27702_0_gram53_right_eq : splitChild? row27702Orientation.signs box27702_0_gram53_run0 0 0 1 11 (93275212752099) true = box27702_0_gram53_right := by decide +kernel

private def box27702_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram53_left.bind (run row27702Orientation.signs 6 0x80915341849384b154b143b1))).map Grid.toRows)
private def box27702_0_gram54_run0 : Option (Grid 12) := box27702_0_gram54_run0Rows.map Grid.ofRows
private theorem box27702_0_gram54_run0_eq : (box27702_0_gram53_left.bind (run row27702Orientation.signs 6 0x80915341849384b154b143b1)) = box27702_0_gram54_run0 := by decide +kernel

private theorem box27702_0_gram54_run : box27702_0_gram53_left.bind (run row27702Orientation.signs 6 0x80915341849384b154b143b1) = box27702_0_gram54_run0 :=
  box27702_0_gram54_run0_eq

private def box27702_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram54_run0 0 0 3 11 (-112249548895737) false).map Grid.toRows)
private def box27702_0_gram54_left : Option (Grid 12) := box27702_0_gram54_leftRows.map Grid.ofRows
private theorem box27702_0_gram54_left_eq : splitChild? row27702Orientation.signs box27702_0_gram54_run0 0 0 3 11 (-112249548895737) false = box27702_0_gram54_left := by decide +kernel

private def box27702_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram54_run0 0 0 3 11 (-112249548895737) true).map Grid.toRows)
private def box27702_0_gram54_right : Option (Grid 12) := box27702_0_gram54_rightRows.map Grid.ofRows
private theorem box27702_0_gram54_right_eq : splitChild? row27702Orientation.signs box27702_0_gram54_run0 0 0 3 11 (-112249548895737) true = box27702_0_gram54_right := by decide +kernel

private def box27702_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram54_left.bind (run row27702Orientation.signs 32 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263b062b261219021603250a4b852b6a1b5618465b3849390836083ba535261b49086b963b9a3b8618498b365b364b361b380b39083ba5343b180b150b140b1b031))).map Grid.toRows)
private def box27702_0_gram55_run0 : Option (Grid 12) := box27702_0_gram55_run0Rows.map Grid.ofRows
private theorem box27702_0_gram55_run0_eq : (box27702_0_gram54_left.bind (run row27702Orientation.signs 32 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263b062b261219021603250a4b852b6a1b5618465b3849390836083ba535261b49086b963b9a3b8618498b365b364b361b380b39083ba5343b180b150b140b1b031)) = box27702_0_gram55_run0 := by decide +kernel

private def box27702_0_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram55_run0.bind (run row27702Orientation.signs 18 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263))).map Grid.toRows)
private def box27702_0_gram55_run32 : Option (Grid 12) := box27702_0_gram55_run32Rows.map Grid.ofRows
private theorem box27702_0_gram55_run32_eq : (box27702_0_gram55_run0.bind (run row27702Orientation.signs 18 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263)) = box27702_0_gram55_run32 := by decide +kernel

private theorem box27702_0_gram55_run : box27702_0_gram54_left.bind (run row27702Orientation.signs 50 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263b062b261219021603250a4b852b6a1b5618465b3849390836083ba535261b49086b963b9a3b8618498b365b364b361b380b39083ba5343b180b150b140b1b031) = box27702_0_gram55_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263b062b261219021603250a4b852b6a1b5618465b3849390836083ba535261b49086b963b9a3b8618498b365b364b361b380b39083ba5343b180b150b140b1b031 box27702_0_gram55_run0_eq (box27702_0_gram55_run32_eq)

def box27702_0_gram55 : Tree 12 := .close 50 0xb4a3ba53a47243b1a2b1534154b042b0b490b2902130b420321032b942a792b6a2b3b263b062b261219021603250a4b852b6a1b5618465b3849390836083ba535261b49086b963b9a3b8618498b365b364b361b380b39083ba5343b180b150b140b1b031
private theorem box27702_0_gram55_checked : box27702_0_gram55.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram54_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram55_run (by decide +kernel)

private def box27702_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram54_right.bind (run row27702Orientation.signs 32 0x329692a532a5a274a953a253a472a2b142b021b0b49052903210a4b842a792b652b6a1b5a2b384939083b263b261526121b063b9a9b8a4b861b598b395b365b380b3ba5353b180b150b1b031))).map Grid.toRows)
private def box27702_0_gram56_run0 : Option (Grid 12) := box27702_0_gram56_run0Rows.map Grid.ofRows
private theorem box27702_0_gram56_run0_eq : (box27702_0_gram54_right.bind (run row27702Orientation.signs 32 0x329692a532a5a274a953a253a472a2b142b021b0b49052903210a4b842a792b652b6a1b5a2b384939083b263b261526121b063b9a9b8a4b861b598b395b365b380b3ba5353b180b150b1b031)) = box27702_0_gram56_run0 := by decide +kernel

private def box27702_0_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram56_run0.bind (run row27702Orientation.signs 6 0x329692a532a5a274a953a253))).map Grid.toRows)
private def box27702_0_gram56_run32 : Option (Grid 12) := box27702_0_gram56_run32Rows.map Grid.ofRows
private theorem box27702_0_gram56_run32_eq : (box27702_0_gram56_run0.bind (run row27702Orientation.signs 6 0x329692a532a5a274a953a253)) = box27702_0_gram56_run32 := by decide +kernel

private theorem box27702_0_gram56_run : box27702_0_gram54_right.bind (run row27702Orientation.signs 38 0x329692a532a5a274a953a253a472a2b142b021b0b49052903210a4b842a792b652b6a1b5a2b384939083b263b261526121b063b9a9b8a4b861b598b395b365b380b3ba5353b180b150b1b031) = box27702_0_gram56_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x329692a532a5a274a953a253a472a2b142b021b0b49052903210a4b842a792b652b6a1b5a2b384939083b263b261526121b063b9a9b8a4b861b598b395b365b380b3ba5353b180b150b1b031 box27702_0_gram56_run0_eq (box27702_0_gram56_run32_eq)

def box27702_0_gram56 : Tree 12 := .close 38 0x329692a532a5a274a953a253a472a2b142b021b0b49052903210a4b842a792b652b6a1b5a2b384939083b263b261526121b063b9a9b8a4b861b598b395b365b380b3ba5353b180b150b1b031
private theorem box27702_0_gram56_checked : box27702_0_gram56.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram56_run (by decide +kernel)

def box27702_0_gram54 : Tree 12 := .split 6 0x80915341849384b154b143b1 3 11 (-112249548895737) box27702_0_gram55 box27702_0_gram56
private theorem box27702_0_gram54_checked : box27702_0_gram54.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram54_run box27702_0_gram54_left_eq box27702_0_gram54_right_eq box27702_0_gram55_checked box27702_0_gram56_checked

private def box27702_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram53_right.bind (run row27702Orientation.signs 20 0x9083608380b4b490908380b4b490908380b45341403152b0a1b5849384b154b143b150b1b041b031))).map Grid.toRows)
private def box27702_0_gram57_run0 : Option (Grid 12) := box27702_0_gram57_run0Rows.map Grid.ofRows
private theorem box27702_0_gram57_run0_eq : (box27702_0_gram53_right.bind (run row27702Orientation.signs 20 0x9083608380b4b490908380b4b490908380b45341403152b0a1b5849384b154b143b150b1b041b031)) = box27702_0_gram57_run0 := by decide +kernel

private theorem box27702_0_gram57_run : box27702_0_gram53_right.bind (run row27702Orientation.signs 20 0x9083608380b4b490908380b4b490908380b45341403152b0a1b5849384b154b143b150b1b041b031) = box27702_0_gram57_run0 :=
  box27702_0_gram57_run0_eq

private def box27702_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram57_run0 0 0 3 11 (-112249548895737) false).map Grid.toRows)
private def box27702_0_gram57_left : Option (Grid 12) := box27702_0_gram57_leftRows.map Grid.ofRows
private theorem box27702_0_gram57_left_eq : splitChild? row27702Orientation.signs box27702_0_gram57_run0 0 0 3 11 (-112249548895737) false = box27702_0_gram57_left := by decide +kernel

private def box27702_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram57_run0 0 0 3 11 (-112249548895737) true).map Grid.toRows)
private def box27702_0_gram57_right : Option (Grid 12) := box27702_0_gram57_rightRows.map Grid.ofRows
private theorem box27702_0_gram57_right_eq : splitChild? row27702Orientation.signs box27702_0_gram57_run0 0 0 3 11 (-112249548895737) true = box27702_0_gram57_right := by decide +kernel

private def box27702_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram57_left.bind (run row27702Orientation.signs 23 0xa274a253a472a2b152b142b021b0b490b2603210a4b8a3b821b661b3b4938493b063ba5360b253b143b140b1b031))).map Grid.toRows)
private def box27702_0_gram58_run0 : Option (Grid 12) := box27702_0_gram58_run0Rows.map Grid.ofRows
private theorem box27702_0_gram58_run0_eq : (box27702_0_gram57_left.bind (run row27702Orientation.signs 23 0xa274a253a472a2b152b142b021b0b490b2603210a4b8a3b821b661b3b4938493b063ba5360b253b143b140b1b031)) = box27702_0_gram58_run0 := by decide +kernel

private theorem box27702_0_gram58_run : box27702_0_gram57_left.bind (run row27702Orientation.signs 23 0xa274a253a472a2b152b142b021b0b490b2603210a4b8a3b821b661b3b4938493b063ba5360b253b143b140b1b031) = box27702_0_gram58_run0 :=
  box27702_0_gram58_run0_eq

def box27702_0_gram58 : Tree 12 := .close 23 0xa274a253a472a2b152b142b021b0b490b2603210a4b8a3b821b661b3b4938493b063ba5360b253b143b140b1b031
private theorem box27702_0_gram58_checked : box27702_0_gram58.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram57_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram58_run (by decide +kernel)

private def box27702_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram57_right.bind (run row27702Orientation.signs 29 0xa274a253a472a2b142b032b052902190a4b842a792b684939083b263a2b1b2612190216063b9a4b852b6618498b386b365b364b391b361b3ba53))).map Grid.toRows)
private def box27702_0_gram59_run0 : Option (Grid 12) := box27702_0_gram59_run0Rows.map Grid.ofRows
private theorem box27702_0_gram59_run0_eq : (box27702_0_gram57_right.bind (run row27702Orientation.signs 29 0xa274a253a472a2b142b032b052902190a4b842a792b684939083b263a2b1b2612190216063b9a4b852b6618498b386b365b364b391b361b3ba53)) = box27702_0_gram59_run0 := by decide +kernel

private theorem box27702_0_gram59_run : box27702_0_gram57_right.bind (run row27702Orientation.signs 29 0xa274a253a472a2b142b032b052902190a4b842a792b684939083b263a2b1b2612190216063b9a4b852b6618498b386b365b364b391b361b3ba53) = box27702_0_gram59_run0 :=
  box27702_0_gram59_run0_eq

def box27702_0_gram59 : Tree 12 := .close 29 0xa274a253a472a2b142b032b052902190a4b842a792b684939083b263a2b1b2612190216063b9a4b852b6618498b386b365b364b391b361b3ba53
private theorem box27702_0_gram59_checked : box27702_0_gram59.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram59_run (by decide +kernel)

def box27702_0_gram57 : Tree 12 := .split 20 0x9083608380b4b490908380b4b490908380b45341403152b0a1b5849384b154b143b150b1b041b031 3 11 (-112249548895737) box27702_0_gram58 box27702_0_gram59
private theorem box27702_0_gram57_checked : box27702_0_gram57.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram53_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram57_run box27702_0_gram57_left_eq box27702_0_gram57_right_eq box27702_0_gram58_checked box27702_0_gram59_checked

def box27702_0_gram53 : Tree 12 := .split 6 0x86b963b9a3b898b391b3ba53 1 11 (93275212752099) box27702_0_gram54 box27702_0_gram57
private theorem box27702_0_gram53_checked : box27702_0_gram53.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram52_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram53_run box27702_0_gram53_left_eq box27702_0_gram53_right_eq box27702_0_gram54_checked box27702_0_gram57_checked

private def box27702_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram52_right.bind (run row27702Orientation.signs 3 0x86b363b998b3))).map Grid.toRows)
private def box27702_0_gram60_run0 : Option (Grid 12) := box27702_0_gram60_run0Rows.map Grid.ofRows
private theorem box27702_0_gram60_run0_eq : (box27702_0_gram52_right.bind (run row27702Orientation.signs 3 0x86b363b998b3)) = box27702_0_gram60_run0 := by decide +kernel

private theorem box27702_0_gram60_run : box27702_0_gram52_right.bind (run row27702Orientation.signs 3 0x86b363b998b3) = box27702_0_gram60_run0 :=
  box27702_0_gram60_run0_eq

private def box27702_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram60_run0 0 0 1 11 (93275212752099) false).map Grid.toRows)
private def box27702_0_gram60_left : Option (Grid 12) := box27702_0_gram60_leftRows.map Grid.ofRows
private theorem box27702_0_gram60_left_eq : splitChild? row27702Orientation.signs box27702_0_gram60_run0 0 0 1 11 (93275212752099) false = box27702_0_gram60_left := by decide +kernel

private def box27702_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram60_run0 0 0 1 11 (93275212752099) true).map Grid.toRows)
private def box27702_0_gram60_right : Option (Grid 12) := box27702_0_gram60_rightRows.map Grid.ofRows
private theorem box27702_0_gram60_right_eq : splitChild? row27702Orientation.signs box27702_0_gram60_run0 0 0 1 11 (93275212752099) true = box27702_0_gram60_right := by decide +kernel

private def box27702_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram60_left.bind (run row27702Orientation.signs 32 0x42a7a274a472a4b1a2b142b1ba212130321042a7a1b5ba85b26385b1a2818261326121303210a1b58163a2b182b1ba81b261326121b082b6a1b5ba8561b38563b263b26121b061b565b381b353b1b031))).map Grid.toRows)
private def box27702_0_gram61_run0 : Option (Grid 12) := box27702_0_gram61_run0Rows.map Grid.ofRows
private theorem box27702_0_gram61_run0_eq : (box27702_0_gram60_left.bind (run row27702Orientation.signs 32 0x42a7a274a472a4b1a2b142b1ba212130321042a7a1b5ba85b26385b1a2818261326121303210a1b58163a2b182b1ba81b261326121b082b6a1b5ba8561b38563b263b26121b061b565b381b353b1b031)) = box27702_0_gram61_run0 := by decide +kernel

private def box27702_0_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram61_run0.bind (run row27702Orientation.signs 8 0x42a7a274a472a4b1a2b142b1ba212130))).map Grid.toRows)
private def box27702_0_gram61_run32 : Option (Grid 12) := box27702_0_gram61_run32Rows.map Grid.ofRows
private theorem box27702_0_gram61_run32_eq : (box27702_0_gram61_run0.bind (run row27702Orientation.signs 8 0x42a7a274a472a4b1a2b142b1ba212130)) = box27702_0_gram61_run32 := by decide +kernel

private theorem box27702_0_gram61_run : box27702_0_gram60_left.bind (run row27702Orientation.signs 40 0x42a7a274a472a4b1a2b142b1ba212130321042a7a1b5ba85b26385b1a2818261326121303210a1b58163a2b182b1ba81b261326121b082b6a1b5ba8561b38563b263b26121b061b565b381b353b1b031) = box27702_0_gram61_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x42a7a274a472a4b1a2b142b1ba212130321042a7a1b5ba85b26385b1a2818261326121303210a1b58163a2b182b1ba81b261326121b082b6a1b5ba8561b38563b263b26121b061b565b381b353b1b031 box27702_0_gram61_run0_eq (box27702_0_gram61_run32_eq)

def box27702_0_gram61 : Tree 12 := .close 40 0x42a7a274a472a4b1a2b142b1ba212130321042a7a1b5ba85b26385b1a2818261326121303210a1b58163a2b182b1ba81b261326121b082b6a1b5ba8561b38563b263b26121b061b565b381b353b1b031
private theorem box27702_0_gram61_checked : box27702_0_gram61.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram61_run (by decide +kernel)

private def box27702_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram60_right.bind (run row27702Orientation.signs 28 0x21b0b263321032b992b621b0b263321021b0a4b8b263ba813210ba85856352b021b065b35341b031a3b8a1b5849384b154b143b1ba81b041))).map Grid.toRows)
private def box27702_0_gram62_run0 : Option (Grid 12) := box27702_0_gram62_run0Rows.map Grid.ofRows
private theorem box27702_0_gram62_run0_eq : (box27702_0_gram60_right.bind (run row27702Orientation.signs 28 0x21b0b263321032b992b621b0b263321021b0a4b8b263ba813210ba85856352b021b065b35341b031a3b8a1b5849384b154b143b1ba81b041)) = box27702_0_gram62_run0 := by decide +kernel

private theorem box27702_0_gram62_run : box27702_0_gram60_right.bind (run row27702Orientation.signs 28 0x21b0b263321032b992b621b0b263321021b0a4b8b263ba813210ba85856352b021b065b35341b031a3b8a1b5849384b154b143b1ba81b041) = box27702_0_gram62_run0 :=
  box27702_0_gram62_run0_eq

private def box27702_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram62_run0 0 0 3 11 (-91825599973579) false).map Grid.toRows)
private def box27702_0_gram62_left : Option (Grid 12) := box27702_0_gram62_leftRows.map Grid.ofRows
private theorem box27702_0_gram62_left_eq : splitChild? row27702Orientation.signs box27702_0_gram62_run0 0 0 3 11 (-91825599973579) false = box27702_0_gram62_left := by decide +kernel

private def box27702_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram62_run0 0 0 3 11 (-91825599973579) true).map Grid.toRows)
private def box27702_0_gram62_right : Option (Grid 12) := box27702_0_gram62_rightRows.map Grid.ofRows
private theorem box27702_0_gram62_right_eq : splitChild? row27702Orientation.signs box27702_0_gram62_run0 0 0 3 11 (-91825599973579) true = box27702_0_gram62_right := by decide +kernel

private def box27702_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram62_left.bind (run row27702Orientation.signs 25 0xb2a4ba84a274a472a2b1ba2142b0213032b9a4b842a792b6ba8584938563b26386b963b932b992b698b365b353b1a2b1b031))).map Grid.toRows)
private def box27702_0_gram63_run0 : Option (Grid 12) := box27702_0_gram63_run0Rows.map Grid.ofRows
private theorem box27702_0_gram63_run0_eq : (box27702_0_gram62_left.bind (run row27702Orientation.signs 25 0xb2a4ba84a274a472a2b1ba2142b0213032b9a4b842a792b6ba8584938563b26386b963b932b992b698b365b353b1a2b1b031)) = box27702_0_gram63_run0 := by decide +kernel

private theorem box27702_0_gram63_run : box27702_0_gram62_left.bind (run row27702Orientation.signs 25 0xb2a4ba84a274a472a2b1ba2142b0213032b9a4b842a792b6ba8584938563b26386b963b932b992b698b365b353b1a2b1b031) = box27702_0_gram63_run0 :=
  box27702_0_gram63_run0_eq

def box27702_0_gram63 : Tree 12 := .close 25 0xb2a4ba84a274a472a2b1ba2142b0213032b9a4b842a792b6ba8584938563b26386b963b932b992b698b365b353b1a2b1b031
private theorem box27702_0_gram63_checked : box27702_0_gram63.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram62_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram63_run (by decide +kernel)

private def box27702_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram62_right.bind (run row27702Orientation.signs 32 0x208682a5a2b4ba84a27486b384938563b2635263a472a2b152b132b14391ba818261ba2142b021b086b963b9a4b842a7a1b561b598b386b365b3a2b391b381b3b2638263ba5353b132b1b0313210))).map Grid.toRows)
private def box27702_0_gram64_run0 : Option (Grid 12) := box27702_0_gram64_run0Rows.map Grid.ofRows
private theorem box27702_0_gram64_run0_eq : (box27702_0_gram62_right.bind (run row27702Orientation.signs 32 0x208682a5a2b4ba84a27486b384938563b2635263a472a2b152b132b14391ba818261ba2142b021b086b963b9a4b842a7a1b561b598b386b365b3a2b391b381b3b2638263ba5353b132b1b0313210)) = box27702_0_gram64_run0 := by decide +kernel

private def box27702_0_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram64_run0.bind (run row27702Orientation.signs 7 0x208682a5a2b4ba84a27486b38493))).map Grid.toRows)
private def box27702_0_gram64_run32 : Option (Grid 12) := box27702_0_gram64_run32Rows.map Grid.ofRows
private theorem box27702_0_gram64_run32_eq : (box27702_0_gram64_run0.bind (run row27702Orientation.signs 7 0x208682a5a2b4ba84a27486b38493)) = box27702_0_gram64_run32 := by decide +kernel

private theorem box27702_0_gram64_run : box27702_0_gram62_right.bind (run row27702Orientation.signs 39 0x208682a5a2b4ba84a27486b384938563b2635263a472a2b152b132b14391ba818261ba2142b021b086b963b9a4b842a7a1b561b598b386b365b3a2b391b381b3b2638263ba5353b132b1b0313210) = box27702_0_gram64_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x208682a5a2b4ba84a27486b384938563b2635263a472a2b152b132b14391ba818261ba2142b021b086b963b9a4b842a7a1b561b598b386b365b3a2b391b381b3b2638263ba5353b132b1b0313210 box27702_0_gram64_run0_eq (box27702_0_gram64_run32_eq)

def box27702_0_gram64 : Tree 12 := .close 39 0x208682a5a2b4ba84a27486b384938563b2635263a472a2b152b132b14391ba818261ba2142b021b086b963b9a4b842a7a1b561b598b386b365b3a2b391b381b3b2638263ba5353b132b1b0313210
private theorem box27702_0_gram64_checked : box27702_0_gram64.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram62_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram64_run (by decide +kernel)

def box27702_0_gram62 : Tree 12 := .split 28 0x21b0b263321032b992b621b0b263321021b0a4b8b263ba813210ba85856352b021b065b35341b031a3b8a1b5849384b154b143b1ba81b041 3 11 (-91825599973579) box27702_0_gram63 box27702_0_gram64
private theorem box27702_0_gram62_checked : box27702_0_gram62.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram62_run box27702_0_gram62_left_eq box27702_0_gram62_right_eq box27702_0_gram63_checked box27702_0_gram64_checked

def box27702_0_gram60 : Tree 12 := .split 3 0x86b363b998b3 1 11 (93275212752099) box27702_0_gram61 box27702_0_gram62
private theorem box27702_0_gram60_checked : box27702_0_gram60.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram52_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram60_run box27702_0_gram60_left_eq box27702_0_gram60_right_eq box27702_0_gram61_checked box27702_0_gram62_checked

def box27702_0_gram52 : Tree 12 := .split 4 0x549050b1b041b031 3 11 (-102037574434658) box27702_0_gram53 box27702_0_gram60
private theorem box27702_0_gram52_checked : box27702_0_gram52.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram44_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram52_run box27702_0_gram52_left_eq box27702_0_gram52_right_eq box27702_0_gram53_checked box27702_0_gram60_checked

def box27702_0_gram44 : Tree 12 := .split 4 0x63b9a3b8a1b5ba53 1 11 (81894450655215) box27702_0_gram45 box27702_0_gram52
private theorem box27702_0_gram44_checked : box27702_0_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram43_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram44_run box27702_0_gram44_left_eq box27702_0_gram44_right_eq box27702_0_gram45_checked box27702_0_gram52_checked

private def box27702_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram43_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b998b3b386))).map Grid.toRows)
private def box27702_0_gram65_run0 : Option (Grid 12) := box27702_0_gram65_run0Rows.map Grid.ofRows
private theorem box27702_0_gram65_run0_eq : (box27702_0_gram43_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b998b3b386)) = box27702_0_gram65_run0 := by decide +kernel

private theorem box27702_0_gram65_run : box27702_0_gram43_right.bind (run row27702Orientation.signs 6 0x63b9b38686b963b998b3b386) = box27702_0_gram65_run0 :=
  box27702_0_gram65_run0_eq

private def box27702_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram65_run0 0 0 1 11 (81894450655215) false).map Grid.toRows)
private def box27702_0_gram65_left : Option (Grid 12) := box27702_0_gram65_leftRows.map Grid.ofRows
private theorem box27702_0_gram65_left_eq : splitChild? row27702Orientation.signs box27702_0_gram65_run0 0 0 1 11 (81894450655215) false = box27702_0_gram65_left := by decide +kernel

private def box27702_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram65_run0 0 0 1 11 (81894450655215) true).map Grid.toRows)
private def box27702_0_gram65_right : Option (Grid 12) := box27702_0_gram65_rightRows.map Grid.ofRows
private theorem box27702_0_gram65_right_eq : splitChild? row27702Orientation.signs box27702_0_gram65_run0 0 0 1 11 (81894450655215) true = box27702_0_gram65_right := by decide +kernel

private def box27702_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram65_left.bind (run row27702Orientation.signs 8 0x312032b6b263321032b621b0b210b031))).map Grid.toRows)
private def box27702_0_gram66_run0 : Option (Grid 12) := box27702_0_gram66_run0Rows.map Grid.ofRows
private theorem box27702_0_gram66_run0_eq : (box27702_0_gram65_left.bind (run row27702Orientation.signs 8 0x312032b6b263321032b621b0b210b031)) = box27702_0_gram66_run0 := by decide +kernel

private theorem box27702_0_gram66_run : box27702_0_gram65_left.bind (run row27702Orientation.signs 8 0x312032b6b263321032b621b0b210b031) = box27702_0_gram66_run0 :=
  box27702_0_gram66_run0_eq

def box27702_0_gram66 : Tree 12 := .close 8 0x312032b6b263321032b621b0b210b031
private theorem box27702_0_gram66_checked : box27702_0_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram65_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram66_run (by decide +kernel)

private def box27702_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram65_right.bind (run row27702Orientation.signs 10 0xb2633210526121b0b031a1b561b565b3ba81b041))).map Grid.toRows)
private def box27702_0_gram67_run0 : Option (Grid 12) := box27702_0_gram67_run0Rows.map Grid.ofRows
private theorem box27702_0_gram67_run0_eq : (box27702_0_gram65_right.bind (run row27702Orientation.signs 10 0xb2633210526121b0b031a1b561b565b3ba81b041)) = box27702_0_gram67_run0 := by decide +kernel

private theorem box27702_0_gram67_run : box27702_0_gram65_right.bind (run row27702Orientation.signs 10 0xb2633210526121b0b031a1b561b565b3ba81b041) = box27702_0_gram67_run0 :=
  box27702_0_gram67_run0_eq

private def box27702_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram67_run0 0 0 3 11 (-62534481990853) false).map Grid.toRows)
private def box27702_0_gram67_left : Option (Grid 12) := box27702_0_gram67_leftRows.map Grid.ofRows
private theorem box27702_0_gram67_left_eq : splitChild? row27702Orientation.signs box27702_0_gram67_run0 0 0 3 11 (-62534481990853) false = box27702_0_gram67_left := by decide +kernel

private def box27702_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram67_run0 0 0 3 11 (-62534481990853) true).map Grid.toRows)
private def box27702_0_gram67_right : Option (Grid 12) := box27702_0_gram67_rightRows.map Grid.ofRows
private theorem box27702_0_gram67_right_eq : splitChild? row27702Orientation.signs box27702_0_gram67_run0 0 0 3 11 (-62534481990853) true = box27702_0_gram67_right := by decide +kernel

private def box27702_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram67_left.bind (run row27702Orientation.signs 32 0x21a8a1b582a5856352638163613252b1a28153618261ba212130321065b3b26381636132a2b1326121303210ba8586b3856361325361326121b063b961b882b665b381b361b353b1b031))).map Grid.toRows)
private def box27702_0_gram68_run0 : Option (Grid 12) := box27702_0_gram68_run0Rows.map Grid.ofRows
private theorem box27702_0_gram68_run0_eq : (box27702_0_gram67_left.bind (run row27702Orientation.signs 32 0x21a8a1b582a5856352638163613252b1a28153618261ba212130321065b3b26381636132a2b1326121303210ba8586b3856361325361326121b063b961b882b665b381b361b353b1b031)) = box27702_0_gram68_run0 := by decide +kernel

private def box27702_0_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram68_run0.bind (run row27702Orientation.signs 5 0x21a8a1b582a585635263))).map Grid.toRows)
private def box27702_0_gram68_run32 : Option (Grid 12) := box27702_0_gram68_run32Rows.map Grid.ofRows
private theorem box27702_0_gram68_run32_eq : (box27702_0_gram68_run0.bind (run row27702Orientation.signs 5 0x21a8a1b582a585635263)) = box27702_0_gram68_run32 := by decide +kernel

private theorem box27702_0_gram68_run : box27702_0_gram67_left.bind (run row27702Orientation.signs 37 0x21a8a1b582a5856352638163613252b1a28153618261ba212130321065b3b26381636132a2b1326121303210ba8586b3856361325361326121b063b961b882b665b381b361b353b1b031) = box27702_0_gram68_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0x21a8a1b582a5856352638163613252b1a28153618261ba212130321065b3b26381636132a2b1326121303210ba8586b3856361325361326121b063b961b882b665b381b361b353b1b031 box27702_0_gram68_run0_eq (box27702_0_gram68_run32_eq)

def box27702_0_gram68 : Tree 12 := .close 37 0x21a8a1b582a5856352638163613252b1a28153618261ba212130321065b3b26381636132a2b1326121303210ba8586b3856361325361326121b063b961b882b665b381b361b353b1b031
private theorem box27702_0_gram68_checked : box27702_0_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram68_run (by decide +kernel)

private def box27702_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram67_right.bind (run row27702Orientation.signs 10 0xb362b210321063b8b39898b321b3b26332b1b031))).map Grid.toRows)
private def box27702_0_gram69_run0 : Option (Grid 12) := box27702_0_gram69_run0Rows.map Grid.ofRows
private theorem box27702_0_gram69_run0_eq : (box27702_0_gram67_right.bind (run row27702Orientation.signs 10 0xb362b210321063b8b39898b321b3b26332b1b031)) = box27702_0_gram69_run0 := by decide +kernel

private theorem box27702_0_gram69_run : box27702_0_gram67_right.bind (run row27702Orientation.signs 10 0xb362b210321063b8b39898b321b3b26332b1b031) = box27702_0_gram69_run0 :=
  box27702_0_gram69_run0_eq

def box27702_0_gram69 : Tree 12 := .close 10 0xb362b210321063b8b39898b321b3b26332b1b031
private theorem box27702_0_gram69_checked : box27702_0_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram69_run (by decide +kernel)

def box27702_0_gram67 : Tree 12 := .split 10 0xb2633210526121b0b031a1b561b565b3ba81b041 3 11 (-62534481990853) box27702_0_gram68 box27702_0_gram69
private theorem box27702_0_gram67_checked : box27702_0_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram65_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram67_run box27702_0_gram67_left_eq box27702_0_gram67_right_eq box27702_0_gram68_checked box27702_0_gram69_checked

def box27702_0_gram65 : Tree 12 := .split 6 0x63b9b38686b963b998b3b386 1 11 (81894450655215) box27702_0_gram66 box27702_0_gram67
private theorem box27702_0_gram65_checked : box27702_0_gram65.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram43_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram65_run box27702_0_gram65_left_eq box27702_0_gram65_right_eq box27702_0_gram66_checked box27702_0_gram67_checked

def box27702_0_gram43 : Tree 12 := .split 1 0xb041 3 11 (-81613625512500) box27702_0_gram44 box27702_0_gram65
private theorem box27702_0_gram43_checked : box27702_0_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram43_run box27702_0_gram43_left_eq box27702_0_gram43_right_eq box27702_0_gram44_checked box27702_0_gram65_checked

def box27702_0_gram35 : Tree 12 := .split 2 0x43b9b093 1 11 (59132926461447) box27702_0_gram36 box27702_0_gram43
theorem box27702_0_gram35_checked : box27702_0_gram35.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram35_run box27702_0_gram35_left_eq box27702_0_gram35_right_eq box27702_0_gram36_checked box27702_0_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
