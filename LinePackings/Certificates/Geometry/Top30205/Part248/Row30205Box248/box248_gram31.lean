module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram30_left.bind (run signs 30 0xa06360b2a351a051b6313120b21061ba60baa5b753b7a3b632b631b6b3a6b296a1962196ba86b165a89465b361b350838673ba70a970983092303120))).map Grid.toRows)
private def box248_gram31_run0 : Option (Grid 12) := box248_gram31_run0Rows.map Grid.ofRows
private theorem box248_gram31_run0_eq : (box248_gram30_left.bind (run signs 30 0xa06360b2a351a051b6313120b21061ba60baa5b753b7a3b632b631b6b3a6b296a1962196ba86b165a89465b361b350838673ba70a970983092303120)) = box248_gram31_run0 := by decide +kernel

private theorem box248_gram31_run : box248_gram30_left.bind (run signs 30 0xa06360b2a351a051b6313120b21061ba60baa5b753b7a3b632b631b6b3a6b296a1962196ba86b165a89465b361b350838673ba70a970983092303120) = box248_gram31_run0 :=
  box248_gram31_run0_eq

def box248_gram31 : Tree 12 := .close 30 0xa06360b2a351a051b6313120b21061ba60baa5b753b7a3b632b631b6b3a6b296a1962196ba86b165a89465b361b350838673ba70a970983092303120
theorem box248_gram31_checked : box248_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram30_left = true :=
  Tree.checkToFrom_close_eq box248_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
