module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

/-! # Gram and frame checks on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram76_left.bind (run signs 23 0x31545493956293b15431312021b943b892b632b631b693a6b296b2659265b16565b361b3b493b453a341a9703120))).map Grid.toRows)
private def box255_gram77_run0 : Option (Grid 12) := box255_gram77_run0Rows.map Grid.ofRows
private theorem box255_gram77_run0_eq : (box255_gram76_left.bind (run signs 23 0x31545493956293b15431312021b943b892b632b631b693a6b296b2659265b16565b361b3b493b453a341a9703120)) = box255_gram77_run0 := by decide +kernel

private theorem box255_gram77_run : box255_gram76_left.bind (run signs 23 0x31545493956293b15431312021b943b892b632b631b693a6b296b2659265b16565b361b3b493b453a341a9703120) = box255_gram77_run0 :=
  box255_gram77_run0_eq

def box255_gram77 : Tree 12 := .close 23 0x31545493956293b15431312021b943b892b632b631b693a6b296b2659265b16565b361b3b493b453a341a9703120
theorem box255_gram77_checked : box255_gram77.checkToFrom signs ((TwelveFrame.finish placements) bounds255) box255_gram76_left = true :=
  Tree.checkToFrom_close_eq box255_gram77_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
