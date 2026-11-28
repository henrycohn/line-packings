module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

/-! # Gram and frame checks on coherence interval 279
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box279_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box279_gram55_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120))).map Grid.toRows)
private def box279_gram63_run0 : Option (Grid 12) := box279_gram63_run0Rows.map Grid.ofRows
private theorem box279_gram63_run0_eq : (box279_gram55_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120)) = box279_gram63_run0 := by decide +kernel

private theorem box279_gram63_run : box279_gram55_right.bind (run signs 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120) = box279_gram63_run0 :=
  box279_gram63_run0_eq

def box279_gram63 : Tree 12 := .close 27 0x5041402121b054b942b921b995b692b6b496b2866485b265b16561a4918465b38653b45364538153615395436582b091543182303120
theorem box279_gram63_checked : box279_gram63.checkToFrom signs ((TwelveFrame.finish placements) bounds279) box279_gram55_right = true :=
  Tree.checkToFrom_close_eq box279_gram63_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
