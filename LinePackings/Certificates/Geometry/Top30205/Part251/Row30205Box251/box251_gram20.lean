module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part251.Row30205Box251.Bounds

/-! # Gram and frame checks on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram19_left.bind (run signs 32 0x842042b940b882b6b496b296b096b2868653645360b26582905254313190823064b943b895b685b693b692b682b632b690b6b496b296b096b2868653b45364538230))).map Grid.toRows)
private def box251_gram20_run0 : Option (Grid 12) := box251_gram20_run0Rows.map Grid.ofRows
private theorem box251_gram20_run0_eq : (box251_gram19_left.bind (run signs 32 0x842042b940b882b6b496b296b096b2868653645360b26582905254313190823064b943b895b685b693b692b682b632b690b6b496b296b096b2868653b45364538230)) = box251_gram20_run0 := by decide +kernel

private def box251_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram20_run0.bind (run signs 1 0x8420))).map Grid.toRows)
private def box251_gram20_run32 : Option (Grid 12) := box251_gram20_run32Rows.map Grid.ofRows
private theorem box251_gram20_run32_eq : (box251_gram20_run0.bind (run signs 1 0x8420)) = box251_gram20_run32 := by decide +kernel

private theorem box251_gram20_run : box251_gram19_left.bind (run signs 33 0x842042b940b882b6b496b296b096b2868653645360b26582905254313190823064b943b895b685b693b692b682b632b690b6b496b296b096b2868653b45364538230) = box251_gram20_run32 :=
  run_from_eq signs 32 1 0x842042b940b882b6b496b296b096b2868653645360b26582905254313190823064b943b895b685b693b692b682b632b690b6b496b296b096b2868653b45364538230 box251_gram20_run0_eq (box251_gram20_run32_eq)

def box251_gram20 : Tree 12 := .close 33 0x842042b940b882b6b496b296b096b2868653645360b26582905254313190823064b943b895b685b693b692b682b632b690b6b496b296b096b2868653b45364538230
theorem box251_gram20_checked : box251_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds251) box251_gram19_left = true :=
  Tree.checkToFrom_close_eq box251_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
