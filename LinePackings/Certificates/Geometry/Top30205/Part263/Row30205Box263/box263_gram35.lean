module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

/-! # Gram and frame checks on coherence interval 263
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box263_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram33_right.bind (run signs 23 0x70b5b075b083708350837063805387a250626052823053b785b632b6b286a28676b572b5b365b265826565b360b3))).map Grid.toRows)
private def box263_gram35_run0 : Option (Grid 12) := box263_gram35_run0Rows.map Grid.ofRows
private theorem box263_gram35_run0_eq : (box263_gram33_right.bind (run signs 23 0x70b5b075b083708350837063805387a250626052823053b785b632b6b286a28676b572b5b365b265826565b360b3)) = box263_gram35_run0 := by decide +kernel

private theorem box263_gram35_run : box263_gram33_right.bind (run signs 23 0x70b5b075b083708350837063805387a250626052823053b785b632b6b286a28676b572b5b365b265826565b360b3) = box263_gram35_run0 :=
  box263_gram35_run0_eq

def box263_gram35 : Tree 12 := .close 23 0x70b5b075b083708350837063805387a250626052823053b785b632b6b286a28676b572b5b365b265826565b360b3
theorem box263_gram35_checked : box263_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds263) box263_gram33_right = true :=
  Tree.checkToFrom_close_eq box263_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
