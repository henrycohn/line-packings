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

private def box318_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram59_left.bind (run signs 19 0x52b0b296506360b26582821085b692b682b681b621b6b296b286b17565b37153615365823120))).map Grid.toRows)
private def box318_gram60_run0 : Option (Grid 12) := box318_gram60_run0Rows.map Grid.ofRows
private theorem box318_gram60_run0_eq : (box318_gram59_left.bind (run signs 19 0x52b0b296506360b26582821085b692b682b681b621b6b296b286b17565b37153615365823120)) = box318_gram60_run0 := by decide +kernel

private theorem box318_gram60_run : box318_gram59_left.bind (run signs 19 0x52b0b296506360b26582821085b692b682b681b621b6b296b286b17565b37153615365823120) = box318_gram60_run0 :=
  box318_gram60_run0_eq

def box318_gram60 : Tree 12 := .close 19 0x52b0b296506360b26582821085b692b682b681b621b6b296b286b17565b37153615365823120
theorem box318_gram60_checked : box318_gram60.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram59_left = true :=
  Tree.checkToFrom_close_eq box318_gram60_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
