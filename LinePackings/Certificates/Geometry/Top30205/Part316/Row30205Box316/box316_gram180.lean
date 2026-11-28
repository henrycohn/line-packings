module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873))).map Grid.toRows)
private def box316_gram180_run0 : Option (Grid 12) := box316_gram180_run0Rows.map Grid.ofRows
private theorem box316_gram180_run0_eq : (box316_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873)) = box316_gram180_run0 := by decide +kernel

private theorem box316_gram180_run : box316_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873) = box316_gram180_run0 :=
  box316_gram180_run0_eq

def box316_gram180 : Tree 12 := .close 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873
theorem box316_gram180_checked : box316_gram180.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram0_right = true :=
  Tree.checkToFrom_close_eq box316_gram180_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
