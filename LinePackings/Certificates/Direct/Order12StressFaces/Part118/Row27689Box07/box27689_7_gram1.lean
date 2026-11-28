module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

/-! # Gram checks for row 27689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram0_left.bind (run row27689Orientation.signs 6 0x75a8321021b785a7b1877531))).map Grid.toRows)
private def box27689_7_gram1_run0 : Option (Grid 12) := box27689_7_gram1_run0Rows.map Grid.ofRows
private theorem box27689_7_gram1_run0_eq : (box27689_7_gram0_left.bind (run row27689Orientation.signs 6 0x75a8321021b785a7b1877531)) = box27689_7_gram1_run0 := by decide +kernel

private theorem box27689_7_gram1_run : box27689_7_gram0_left.bind (run row27689Orientation.signs 6 0x75a8321021b785a7b1877531) = box27689_7_gram1_run0 :=
  box27689_7_gram1_run0_eq

private def box27689_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram1_run0 0 0 3 7 (85646109407477) false).map Grid.toRows)
private def box27689_7_gram1_left : Option (Grid 12) := box27689_7_gram1_leftRows.map Grid.ofRows
private theorem box27689_7_gram1_left_eq : splitChild? row27689Orientation.signs box27689_7_gram1_run0 0 0 3 7 (85646109407477) false = box27689_7_gram1_left := by decide +kernel

private def box27689_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram1_run0 0 0 3 7 (85646109407477) true).map Grid.toRows)
private def box27689_7_gram1_right : Option (Grid 12) := box27689_7_gram1_rightRows.map Grid.ofRows
private theorem box27689_7_gram1_right_eq : splitChild? row27689Orientation.signs box27689_7_gram1_run0 0 0 3 7 (85646109407477) true = box27689_7_gram1_right := by decide +kernel

private def box27689_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram1_left.bind (run row27689Orientation.signs 26 0xb174b490b187b083b0737153735180517031403143b985a7b387b4857185437575a3b5735073b07254717351713085a775a37031))).map Grid.toRows)
private def box27689_7_gram2_run0 : Option (Grid 12) := box27689_7_gram2_run0Rows.map Grid.ofRows
private theorem box27689_7_gram2_run0_eq : (box27689_7_gram1_left.bind (run row27689Orientation.signs 26 0xb174b490b187b083b0737153735180517031403143b985a7b387b4857185437575a3b5735073b07254717351713085a775a37031)) = box27689_7_gram2_run0 := by decide +kernel

private theorem box27689_7_gram2_run : box27689_7_gram1_left.bind (run row27689Orientation.signs 26 0xb174b490b187b083b0737153735180517031403143b985a7b387b4857185437575a3b5735073b07254717351713085a775a37031) = box27689_7_gram2_run0 :=
  box27689_7_gram2_run0_eq

def box27689_7_gram2 : Tree 12 := .close 26 0xb174b490b187b083b0737153735180517031403143b985a7b387b4857185437575a3b5735073b07254717351713085a775a37031
private theorem box27689_7_gram2_checked : box27689_7_gram2.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram2_run (by decide +kernel)

private def box27689_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram1_right.bind (run row27689Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27689_7_gram3_run0 : Option (Grid 12) := box27689_7_gram3_run0Rows.map Grid.ofRows
private theorem box27689_7_gram3_run0_eq : (box27689_7_gram1_right.bind (run row27689Orientation.signs 1 0x3271)) = box27689_7_gram3_run0 := by decide +kernel

private theorem box27689_7_gram3_run : box27689_7_gram1_right.bind (run row27689Orientation.signs 1 0x3271) = box27689_7_gram3_run0 :=
  box27689_7_gram3_run0_eq

def box27689_7_gram3 : Tree 12 := .close 1 0x3271
private theorem box27689_7_gram3_checked : box27689_7_gram3.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram3_run (by decide +kernel)

def box27689_7_gram1 : Tree 12 := .split 6 0x75a8321021b785a7b1877531 3 7 (85646109407477) box27689_7_gram2 box27689_7_gram3
theorem box27689_7_gram1_checked : box27689_7_gram1.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram1_run box27689_7_gram1_left_eq box27689_7_gram1_right_eq box27689_7_gram2_checked box27689_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
