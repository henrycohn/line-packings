module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

/-! # Gram and frame checks on coherence interval 276
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box276_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram68_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1))).map Grid.toRows)
private def box276_gram86_run0 : Option (Grid 12) := box276_gram86_run0Rows.map Grid.ofRows
private theorem box276_gram86_run0_eq : (box276_gram68_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1)) = box276_gram86_run0 := by decide +kernel

private theorem box276_gram86_run : box276_gram68_right.bind (run signs 9 0x206565b360b3509350839543b072905260b1) = box276_gram86_run0 :=
  box276_gram86_run0_eq

def box276_gram86 : Tree 12 := .close 9 0x206565b360b3509350839543b072905260b1
theorem box276_gram86_checked : box276_gram86.checkToFrom signs ((TwelveFrame.finish placements) bounds276) box276_gram68_right = true :=
  Tree.checkToFrom_close_eq box276_gram86_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
