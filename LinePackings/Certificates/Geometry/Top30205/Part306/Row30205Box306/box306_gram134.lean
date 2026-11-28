module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873))).map Grid.toRows)
private def box306_gram134_run0 : Option (Grid 12) := box306_gram134_run0Rows.map Grid.ofRows
private theorem box306_gram134_run0_eq : (box306_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873)) = box306_gram134_run0 := by decide +kernel

private theorem box306_gram134_run : box306_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873) = box306_gram134_run0 :=
  box306_gram134_run0_eq

def box306_gram134 : Tree 12 := .close 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873
theorem box306_gram134_checked : box306_gram134.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram0_right = true :=
  Tree.checkToFrom_close_eq box306_gram134_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
