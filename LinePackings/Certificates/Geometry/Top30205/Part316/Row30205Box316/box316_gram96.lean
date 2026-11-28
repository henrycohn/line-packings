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

private def box316_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram92_right.bind (run signs 27 0x53415431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210))).map Grid.toRows)
private def box316_gram96_run0 : Option (Grid 12) := box316_gram96_run0Rows.map Grid.ofRows
private theorem box316_gram96_run0_eq : (box316_gram92_right.bind (run signs 27 0x53415431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210)) = box316_gram96_run0 := by decide +kernel

private theorem box316_gram96_run : box316_gram92_right.bind (run signs 27 0x53415431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210) = box316_gram96_run0 :=
  box316_gram96_run0_eq

def box316_gram96 : Tree 12 := .close 27 0x53415431312054b943b895b632b6b4962196b28661a49184325465b386737653b4536453615395439143658293b15431215031208210
theorem box316_gram96_checked : box316_gram96.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram92_right = true :=
  Tree.checkToFrom_close_eq box316_gram96_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
