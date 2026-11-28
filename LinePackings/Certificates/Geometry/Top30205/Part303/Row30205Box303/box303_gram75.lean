module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram74_left.bind (run signs 12 0xb0757083706380535062605287b376b385b365b360b3b083))).map Grid.toRows)
private def box303_gram75_run0 : Option (Grid 12) := box303_gram75_run0Rows.map Grid.ofRows
private theorem box303_gram75_run0_eq : (box303_gram74_left.bind (run signs 12 0xb0757083706380535062605287b376b385b365b360b3b083)) = box303_gram75_run0 := by decide +kernel

private theorem box303_gram75_run : box303_gram74_left.bind (run signs 12 0xb0757083706380535062605287b376b385b365b360b3b083) = box303_gram75_run0 :=
  box303_gram75_run0_eq

def box303_gram75 : Tree 12 := .close 12 0xb0757083706380535062605287b376b385b365b360b3b083
theorem box303_gram75_checked : box303_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram74_left = true :=
  Tree.checkToFrom_close_eq box303_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
