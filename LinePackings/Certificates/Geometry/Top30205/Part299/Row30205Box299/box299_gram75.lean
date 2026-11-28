module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

/-! # Gram and frame checks on coherence interval 299
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box299_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram67_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b45364538153615395436582543182303120))).map Grid.toRows)
private def box299_gram75_run0 : Option (Grid 12) := box299_gram75_run0Rows.map Grid.ofRows
private theorem box299_gram75_run0_eq : (box299_gram67_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b45364538153615395436582543182303120)) = box299_gram75_run0 := by decide +kernel

private theorem box299_gram75_run : box299_gram67_right.bind (run signs 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b45364538153615395436582543182303120) = box299_gram75_run0 :=
  box299_gram75_run0_eq

def box299_gram75 : Tree 12 := .close 31 0x504240515431312054b942b921b943b895b692b632b6b496b28664854285b2653265b165918465b361b38653b45364538153615395436582543182303120
theorem box299_gram75_checked : box299_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram67_right = true :=
  Tree.checkToFrom_close_eq box299_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
