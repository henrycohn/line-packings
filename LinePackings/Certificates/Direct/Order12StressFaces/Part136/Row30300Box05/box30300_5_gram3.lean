module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Box05.Bounds

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30300_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram2_left.bind (run row30300Orientation.signs 10 0x91545491a2549154549191545491a94121949154))).map Grid.toRows)
private def box30300_5_gram3_run0 : Option (Grid 12) := box30300_5_gram3_run0Rows.map Grid.ofRows
private theorem box30300_5_gram3_run0_eq : (box30300_5_gram2_left.bind (run row30300Orientation.signs 10 0x91545491a2549154549191545491a94121949154)) = box30300_5_gram3_run0 := by decide +kernel

private theorem box30300_5_gram3_run : box30300_5_gram2_left.bind (run row30300Orientation.signs 10 0x91545491a2549154549191545491a94121949154) = box30300_5_gram3_run0 :=
  box30300_5_gram3_run0_eq

private def box30300_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram3_run0 0 0 5 6 (62299897151799) false).map Grid.toRows)
private def box30300_5_gram3_left : Option (Grid 12) := box30300_5_gram3_leftRows.map Grid.ofRows
private theorem box30300_5_gram3_left_eq : splitChild? row30300Orientation.signs box30300_5_gram3_run0 0 0 5 6 (62299897151799) false = box30300_5_gram3_left := by decide +kernel

private def box30300_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram3_run0 0 0 5 6 (62299897151799) true).map Grid.toRows)
private def box30300_5_gram3_right : Option (Grid 12) := box30300_5_gram3_rightRows.map Grid.ofRows
private theorem box30300_5_gram3_right_eq : splitChild? row30300Orientation.signs box30300_5_gram3_run0 0 0 5 6 (62299897151799) true = box30300_5_gram3_right := by decide +kernel

private def box30300_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram3_left.bind (run row30300Orientation.signs 19 0xb3a7ba73ba61b361a3613120b19831a6a165816565a4619498648564a65496542154a6529651))).map Grid.toRows)
private def box30300_5_gram4_run0 : Option (Grid 12) := box30300_5_gram4_run0Rows.map Grid.ofRows
private theorem box30300_5_gram4_run0_eq : (box30300_5_gram3_left.bind (run row30300Orientation.signs 19 0xb3a7ba73ba61b361a3613120b19831a6a165816565a4619498648564a65496542154a6529651)) = box30300_5_gram4_run0 := by decide +kernel

private theorem box30300_5_gram4_run : box30300_5_gram3_left.bind (run row30300Orientation.signs 19 0xb3a7ba73ba61b361a3613120b19831a6a165816565a4619498648564a65496542154a6529651) = box30300_5_gram4_run0 :=
  box30300_5_gram4_run0_eq

def box30300_5_gram4 : Tree 12 := .close 19 0xb3a7ba73ba61b361a3613120b19831a6a165816565a4619498648564a65496542154a6529651
private theorem box30300_5_gram4_checked : box30300_5_gram4.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30300_5_gram4_run (by decide +kernel)

private def box30300_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram3_right.bind (run row30300Orientation.signs 28 0x653263a1321053a831a8a3b7ba61b361a3613120b19831a6a195619498648564a954a6549654815454919651a68585649154615421545491))).map Grid.toRows)
private def box30300_5_gram5_run0 : Option (Grid 12) := box30300_5_gram5_run0Rows.map Grid.ofRows
private theorem box30300_5_gram5_run0_eq : (box30300_5_gram3_right.bind (run row30300Orientation.signs 28 0x653263a1321053a831a8a3b7ba61b361a3613120b19831a6a195619498648564a954a6549654815454919651a68585649154615421545491)) = box30300_5_gram5_run0 := by decide +kernel

private theorem box30300_5_gram5_run : box30300_5_gram3_right.bind (run row30300Orientation.signs 28 0x653263a1321053a831a8a3b7ba61b361a3613120b19831a6a195619498648564a954a6549654815454919651a68585649154615421545491) = box30300_5_gram5_run0 :=
  box30300_5_gram5_run0_eq

def box30300_5_gram5 : Tree 12 := .close 28 0x653263a1321053a831a8a3b7ba61b361a3613120b19831a6a195619498648564a954a6549654815454919651a68585649154615421545491
private theorem box30300_5_gram5_checked : box30300_5_gram5.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box30300_5_gram5_run (by decide +kernel)

def box30300_5_gram3 : Tree 12 := .split 10 0x91545491a2549154549191545491a94121949154 5 6 (62299897151799) box30300_5_gram4 box30300_5_gram5
theorem box30300_5_gram3_checked : box30300_5_gram3.checkToFrom row30300Orientation.signs (fun _ => false) box30300_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box30300_5_gram3_run box30300_5_gram3_left_eq box30300_5_gram3_right_eq box30300_5_gram4_checked box30300_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
