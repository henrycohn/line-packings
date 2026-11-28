module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1200_left.bind (run row27686Orientation.signs 18 0x213032102130321070322130321021303210a273213032108230213075a1437132718731))).map Grid.toRows)
private def box27686_12_gram1201_run0 : Option (Grid 12) := box27686_12_gram1201_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1201_run0_eq : (box27686_12_gram1200_left.bind (run row27686Orientation.signs 18 0x213032102130321070322130321021303210a273213032108230213075a1437132718731)) = box27686_12_gram1201_run0 := by decide +kernel

private theorem box27686_12_gram1201_run : box27686_12_gram1200_left.bind (run row27686Orientation.signs 18 0x213032102130321070322130321021303210a273213032108230213075a1437132718731) = box27686_12_gram1201_run0 :=
  box27686_12_gram1201_run0_eq

private def box27686_12_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1201_run0 0 0 3 7 (134225985611385) false).map Grid.toRows)
private def box27686_12_gram1201_left : Option (Grid 12) := box27686_12_gram1201_leftRows.map Grid.ofRows
private theorem box27686_12_gram1201_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1201_run0 0 0 3 7 (134225985611385) false = box27686_12_gram1201_left := by decide +kernel

private def box27686_12_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1201_run0 0 0 3 7 (134225985611385) true).map Grid.toRows)
private def box27686_12_gram1201_right : Option (Grid 12) := box27686_12_gram1201_rightRows.map Grid.ofRows
private theorem box27686_12_gram1201_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1201_run0 0 0 3 7 (134225985611385) true = box27686_12_gram1201_right := by decide +kernel

private def box27686_12_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1201_left.bind (run row27686Orientation.signs 5 0x84939830827380737031))).map Grid.toRows)
private def box27686_12_gram1202_run0 : Option (Grid 12) := box27686_12_gram1202_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1202_run0_eq : (box27686_12_gram1201_left.bind (run row27686Orientation.signs 5 0x84939830827380737031)) = box27686_12_gram1202_run0 := by decide +kernel

private theorem box27686_12_gram1202_run : box27686_12_gram1201_left.bind (run row27686Orientation.signs 5 0x84939830827380737031) = box27686_12_gram1202_run0 :=
  box27686_12_gram1202_run0_eq

private def box27686_12_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1202_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram1202_left : Option (Grid 12) := box27686_12_gram1202_leftRows.map Grid.ofRows
private theorem box27686_12_gram1202_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1202_run0 0 0 1 10 (89861023753827) false = box27686_12_gram1202_left := by decide +kernel

private def box27686_12_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1202_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram1202_right : Option (Grid 12) := box27686_12_gram1202_rightRows.map Grid.ofRows
private theorem box27686_12_gram1202_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1202_run0 0 0 1 10 (89861023753827) true = box27686_12_gram1202_right := by decide +kernel

private def box27686_12_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1202_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_12_gram1203_run0 : Option (Grid 12) := box27686_12_gram1203_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1203_run0_eq : (box27686_12_gram1202_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271)) = box27686_12_gram1203_run0 := by decide +kernel

private theorem box27686_12_gram1203_run : box27686_12_gram1202_left.bind (run row27686Orientation.signs 10 0x8174817387a1849084a7807387a282a1a471a271) = box27686_12_gram1203_run0 :=
  box27686_12_gram1203_run0_eq

def box27686_12_gram1203 : Tree 12 := .close 10 0x8174817387a1849084a7807387a282a1a471a271
private theorem box27686_12_gram1203_checked : box27686_12_gram1203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1202_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1203_run (by decide +kernel)

private def box27686_12_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1202_right.bind (run row27686Orientation.signs 32 0xa871873171848174817387a1873184a08490984084a7a487a08771848193708391738173807387a1a481408184718490a480984084a7917497838173807387a1a0518490984084a78073507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_12_gram1204_run0 : Option (Grid 12) := box27686_12_gram1204_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1204_run0_eq : (box27686_12_gram1202_right.bind (run row27686Orientation.signs 32 0xa871873171848174817387a1873184a08490984084a7a487a08771848193708391738173807387a1a481408184718490a480984084a7917497838173807387a1a0518490984084a78073507387a275a182a1a471a271)) = box27686_12_gram1204_run0 := by decide +kernel

private def box27686_12_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1204_run0.bind (run row27686Orientation.signs 11 0xa871873171848174817387a1873184a08490984084a7))).map Grid.toRows)
private def box27686_12_gram1204_run32 : Option (Grid 12) := box27686_12_gram1204_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1204_run32_eq : (box27686_12_gram1204_run0.bind (run row27686Orientation.signs 11 0xa871873171848174817387a1873184a08490984084a7)) = box27686_12_gram1204_run32 := by decide +kernel

private theorem box27686_12_gram1204_run : box27686_12_gram1202_right.bind (run row27686Orientation.signs 43 0xa871873171848174817387a1873184a08490984084a7a487a08771848193708391738173807387a1a481408184718490a480984084a7917497838173807387a1a0518490984084a78073507387a275a182a1a471a271) = box27686_12_gram1204_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa871873171848174817387a1873184a08490984084a7a487a08771848193708391738173807387a1a481408184718490a480984084a7917497838173807387a1a0518490984084a78073507387a275a182a1a471a271 box27686_12_gram1204_run0_eq (box27686_12_gram1204_run32_eq)

def box27686_12_gram1204 : Tree 12 := .close 43 0xa871873171848174817387a1873184a08490984084a7a487a08771848193708391738173807387a1a481408184718490a480984084a7917497838173807387a1a0518490984084a78073507387a275a182a1a471a271
private theorem box27686_12_gram1204_checked : box27686_12_gram1204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1202_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1204_run (by decide +kernel)

def box27686_12_gram1202 : Tree 12 := .split 5 0x84939830827380737031 1 10 (89861023753827) box27686_12_gram1203 box27686_12_gram1204
private theorem box27686_12_gram1202_checked : box27686_12_gram1202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1201_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1202_run box27686_12_gram1202_left_eq box27686_12_gram1202_right_eq box27686_12_gram1203_checked box27686_12_gram1204_checked

private def box27686_12_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1201_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_12_gram1205_run0 : Option (Grid 12) := box27686_12_gram1205_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1205_run0_eq : (box27686_12_gram1201_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531)) = box27686_12_gram1205_run0 := by decide +kernel

private theorem box27686_12_gram1205_run : box27686_12_gram1201_right.bind (run row27686Orientation.signs 10 0xa18787a571a5a1758573713287a1327187317531) = box27686_12_gram1205_run0 :=
  box27686_12_gram1205_run0_eq

def box27686_12_gram1205 : Tree 12 := .close 10 0xa18787a571a5a1758573713287a1327187317531
private theorem box27686_12_gram1205_checked : box27686_12_gram1205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1201_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1205_run (by decide +kernel)

def box27686_12_gram1201 : Tree 12 := .split 18 0x213032102130321070322130321021303210a273213032108230213075a1437132718731 3 7 (134225985611385) box27686_12_gram1202 box27686_12_gram1205
theorem box27686_12_gram1201_checked : box27686_12_gram1201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1200_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1201_run box27686_12_gram1201_left_eq box27686_12_gram1201_right_eq box27686_12_gram1202_checked box27686_12_gram1205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
