module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram78_right.bind (run signs 26 0x5431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210))).map Grid.toRows)
private def box312_gram82_run0 : Option (Grid 12) := box312_gram82_run0Rows.map Grid.ofRows
private theorem box312_gram82_run0_eq : (box312_gram78_right.bind (run signs 26 0x5431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210)) = box312_gram82_run0 := by decide +kernel

private theorem box312_gram82_run : box312_gram78_right.bind (run signs 26 0x5431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210) = box312_gram82_run0 :=
  box312_gram82_run0_eq

def box312_gram82 : Tree 12 := .close 26 0x5431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210
theorem box312_gram82_checked : box312_gram82.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram78_right = true :=
  Tree.checkToFrom_close_eq box312_gram82_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
