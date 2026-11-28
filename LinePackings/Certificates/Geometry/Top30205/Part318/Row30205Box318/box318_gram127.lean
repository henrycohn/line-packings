module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

/-! # Gram and frame checks on coherence interval 318
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box318_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram126_left.bind (run signs 17 0x30b770b5b07570835083706380535062605285b753b787b376b365b360b3b0835083))).map Grid.toRows)
private def box318_gram127_run0 : Option (Grid 12) := box318_gram127_run0Rows.map Grid.ofRows
private theorem box318_gram127_run0_eq : (box318_gram126_left.bind (run signs 17 0x30b770b5b07570835083706380535062605285b753b787b376b365b360b3b0835083)) = box318_gram127_run0 := by decide +kernel

private theorem box318_gram127_run : box318_gram126_left.bind (run signs 17 0x30b770b5b07570835083706380535062605285b753b787b376b365b360b3b0835083) = box318_gram127_run0 :=
  box318_gram127_run0_eq

def box318_gram127 : Tree 12 := .close 17 0x30b770b5b07570835083706380535062605285b753b787b376b365b360b3b0835083
theorem box318_gram127_checked : box318_gram127.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram126_left = true :=
  Tree.checkToFrom_close_eq box318_gram127_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
