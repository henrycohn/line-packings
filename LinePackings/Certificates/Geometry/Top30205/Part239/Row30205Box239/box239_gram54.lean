module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

/-! # Gram and frame checks on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram42_right.bind (run signs 7 0x206565b360b35093b083b0729052))).map Grid.toRows)
private def box239_gram54_run0 : Option (Grid 12) := box239_gram54_run0Rows.map Grid.ofRows
private theorem box239_gram54_run0_eq : (box239_gram42_right.bind (run signs 7 0x206565b360b35093b083b0729052)) = box239_gram54_run0 := by decide +kernel

private theorem box239_gram54_run : box239_gram42_right.bind (run signs 7 0x206565b360b35093b083b0729052) = box239_gram54_run0 :=
  box239_gram54_run0_eq

def box239_gram54 : Tree 12 := .close 7 0x206565b360b35093b083b0729052
theorem box239_gram54_checked : box239_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds239) box239_gram42_right = true :=
  Tree.checkToFrom_close_eq box239_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
