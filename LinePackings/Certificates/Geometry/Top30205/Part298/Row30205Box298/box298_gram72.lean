module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

/-! # Gram and frame checks on coherence interval 298
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box298_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box298_gram68_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120))).map Grid.toRows)
private def box298_gram72_run0 : Option (Grid 12) := box298_gram72_run0Rows.map Grid.ofRows
private theorem box298_gram72_run0_eq : (box298_gram68_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120)) = box298_gram72_run0 := by decide +kernel

private theorem box298_gram72_run : box298_gram68_right.bind (run signs 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120) = box298_gram72_run0 :=
  box298_gram72_run0_eq

def box298_gram72 : Tree 12 := .close 27 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b45364538153615395436582543182303120
theorem box298_gram72_checked : box298_gram72.checkToFrom signs ((TwelveFrame.finish placements) bounds298) box298_gram68_right = true :=
  Tree.checkToFrom_close_eq box298_gram72_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
