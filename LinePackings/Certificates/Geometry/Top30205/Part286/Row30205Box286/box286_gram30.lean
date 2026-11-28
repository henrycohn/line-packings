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

private def box286_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box286_gram29_left.bind (run signs 27 0xb75272b0b270b29672b570837063765360b26582b0628062821092b682b681b621b6b296b286b1758673765371536153658282303120))).map Grid.toRows)
private def box286_gram30_run0 : Option (Grid 12) := box286_gram30_run0Rows.map Grid.ofRows
private theorem box286_gram30_run0_eq : (box286_gram29_left.bind (run signs 27 0xb75272b0b270b29672b570837063765360b26582b0628062821092b682b681b621b6b296b286b1758673765371536153658282303120)) = box286_gram30_run0 := by decide +kernel

private theorem box286_gram30_run : box286_gram29_left.bind (run signs 27 0xb75272b0b270b29672b570837063765360b26582b0628062821092b682b681b621b6b296b286b1758673765371536153658282303120) = box286_gram30_run0 :=
  box286_gram30_run0_eq

def box286_gram30 : Tree 12 := .close 27 0xb75272b0b270b29672b570837063765360b26582b0628062821092b682b681b621b6b296b286b1758673765371536153658282303120
theorem box286_gram30_checked : box286_gram30.checkToFrom signs ((TwelveFrame.finish placements) bounds286) box286_gram29_left = true :=
  Tree.checkToFrom_close_eq box286_gram30_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
