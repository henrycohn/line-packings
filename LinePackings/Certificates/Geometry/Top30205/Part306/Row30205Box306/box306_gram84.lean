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

private def box306_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram80_right.bind (run signs 16 0x6052605165b961b9b16561a4918465b364538153615395436582543182303120))).map Grid.toRows)
private def box306_gram84_run0 : Option (Grid 12) := box306_gram84_run0Rows.map Grid.ofRows
private theorem box306_gram84_run0_eq : (box306_gram80_right.bind (run signs 16 0x6052605165b961b9b16561a4918465b364538153615395436582543182303120)) = box306_gram84_run0 := by decide +kernel

private theorem box306_gram84_run : box306_gram80_right.bind (run signs 16 0x6052605165b961b9b16561a4918465b364538153615395436582543182303120) = box306_gram84_run0 :=
  box306_gram84_run0_eq

def box306_gram84 : Tree 12 := .close 16 0x6052605165b961b9b16561a4918465b364538153615395436582543182303120
theorem box306_gram84_checked : box306_gram84.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram80_right = true :=
  Tree.checkToFrom_close_eq box306_gram84_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
