module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram76_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120))).map Grid.toRows)
private def box303_gram80_run0 : Option (Grid 12) := box303_gram80_run0Rows.map Grid.ofRows
private theorem box303_gram80_run0_eq : (box303_gram76_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120)) = box303_gram80_run0 := by decide +kernel

private theorem box303_gram80_run : box303_gram76_right.bind (run signs 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120) = box303_gram80_run0 :=
  box303_gram80_run0_eq

def box303_gram80 : Tree 12 := .close 28 0x53415431312054b921b943b895b692b632b6b496b286b265b16561a49184325465b38653b453645381536153954365825431215082303120
theorem box303_gram80_checked : box303_gram80.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram76_right = true :=
  Tree.checkToFrom_close_eq box303_gram80_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
