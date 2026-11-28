module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

/-! # Gram and frame checks on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram21_left.bind (run signs 32 0x40b940b8b496b096645360b265829052543131908230312064b943b895b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b1543182303120))).map Grid.toRows)
private def box254_gram22_run0 : Option (Grid 12) := box254_gram22_run0Rows.map Grid.ofRows
private theorem box254_gram22_run0_eq : (box254_gram21_left.bind (run signs 32 0x40b940b8b496b096645360b265829052543131908230312064b943b895b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b1543182303120)) = box254_gram22_run0 := by decide +kernel

private def box254_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram22_run0.bind (run signs 8 0x40b940b8b496b096645360b265829052))).map Grid.toRows)
private def box254_gram22_run32 : Option (Grid 12) := box254_gram22_run32Rows.map Grid.ofRows
private theorem box254_gram22_run32_eq : (box254_gram22_run0.bind (run signs 8 0x40b940b8b496b096645360b265829052)) = box254_gram22_run32 := by decide +kernel

private theorem box254_gram22_run : box254_gram21_left.bind (run signs 40 0x40b940b8b496b096645360b265829052543131908230312064b943b895b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b1543182303120) = box254_gram22_run32 :=
  run_from_eq signs 32 8 0x40b940b8b496b096645360b265829052543131908230312064b943b895b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b1543182303120 box254_gram22_run0_eq (box254_gram22_run32_eq)

def box254_gram22 : Tree 12 := .close 40 0x40b940b8b496b096645360b265829052543131908230312064b943b895b685b693b682b632b691b621b690b6b496b296b096b286b17591848653b45364538153715361536582905293b1543182303120
theorem box254_gram22_checked : box254_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds254) box254_gram21_left = true :=
  Tree.checkToFrom_close_eq box254_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
