module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram92_right.bind (run signs 32 0x6052605165b961b9b1659184508361539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b3b4536453715365825431215082303120))).map Grid.toRows)
private def box317_gram100_run0 : Option (Grid 12) := box317_gram100_run0Rows.map Grid.ofRows
private theorem box317_gram100_run0_eq : (box317_gram92_right.bind (run signs 32 0x6052605165b961b9b1659184508361539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b3b4536453715365825431215082303120)) = box317_gram100_run0 := by decide +kernel

private def box317_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram100_run0.bind (run signs 5 0x6052605165b961b9b165))).map Grid.toRows)
private def box317_gram100_run32 : Option (Grid 12) := box317_gram100_run32Rows.map Grid.ofRows
private theorem box317_gram100_run32_eq : (box317_gram100_run0.bind (run signs 5 0x6052605165b961b9b165)) = box317_gram100_run32 := by decide +kernel

private theorem box317_gram100_run : box317_gram92_right.bind (run signs 37 0x6052605165b961b9b1659184508361539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b3b4536453715365825431215082303120) = box317_gram100_run32 :=
  run_from_eq signs 32 5 0x6052605165b961b9b1659184508361539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b3b4536453715365825431215082303120 box317_gram100_run0_eq (box317_gram100_run32_eq)

def box317_gram100 : Tree 12 := .close 37 0x6052605165b961b9b1659184508361539543658254318230312061b943b898b685b693b632b681b6b496b286b17561a421a491848254325465b3b4536453715365825431215082303120
theorem box317_gram100_checked : box317_gram100.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram92_right = true :=
  Tree.checkToFrom_close_eq box317_gram100_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
