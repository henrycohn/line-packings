module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part297.Row30205Box297.Bounds

/-! # Gram and frame checks on coherence interval 297
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box297_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box297_gram66_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120))).map Grid.toRows)
private def box297_gram70_run0 : Option (Grid 12) := box297_gram70_run0Rows.map Grid.ofRows
private theorem box297_gram70_run0_eq : (box297_gram66_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120)) = box297_gram70_run0 := by decide +kernel

private theorem box297_gram70_run : box297_gram66_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120) = box297_gram70_run0 :=
  box297_gram70_run0_eq

def box297_gram70 : Tree 12 := .close 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120
theorem box297_gram70_checked : box297_gram70.checkToFrom signs ((TwelveFrame.finish placements) bounds297) box297_gram66_right = true :=
  Tree.checkToFrom_close_eq box297_gram70_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
