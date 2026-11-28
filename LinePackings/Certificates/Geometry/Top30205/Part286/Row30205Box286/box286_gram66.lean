module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part286.Row30205Box286.Bounds

/-! # Gram and frame checks on coherence interval 286
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box286_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box286_gram62_right.bind (run signs 4 0x54b995b6b49665b3))).map Grid.toRows)
private def box286_gram66_run0 : Option (Grid 12) := box286_gram66_run0Rows.map Grid.ofRows
private theorem box286_gram66_run0_eq : (box286_gram62_right.bind (run signs 4 0x54b995b6b49665b3)) = box286_gram66_run0 := by decide +kernel

private theorem box286_gram66_run : box286_gram62_right.bind (run signs 4 0x54b995b6b49665b3) = box286_gram66_run0 :=
  box286_gram66_run0_eq

def box286_gram66 : Tree 12 := .close 4 0x54b995b6b49665b3
theorem box286_gram66_checked : box286_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds286) box286_gram62_right = true :=
  Tree.checkToFrom_close_eq box286_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
