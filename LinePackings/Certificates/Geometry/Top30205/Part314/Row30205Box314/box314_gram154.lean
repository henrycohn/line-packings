module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

/-! # Gram and frame checks on coherence interval 314
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box314_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram150_right.bind (run signs 32 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120))).map Grid.toRows)
private def box314_gram154_run0 : Option (Grid 12) := box314_gram154_run0Rows.map Grid.ofRows
private theorem box314_gram154_run0_eq : (box314_gram150_right.bind (run signs 32 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120)) = box314_gram154_run0 := by decide +kernel

private def box314_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram154_run0.bind (run signs 18 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b16051))).map Grid.toRows)
private def box314_gram154_run32 : Option (Grid 12) := box314_gram154_run32Rows.map Grid.ofRows
private theorem box314_gram154_run32_eq : (box314_gram154_run0.bind (run signs 18 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b16051)) = box314_gram154_run32 := by decide +kernel

private theorem box314_gram154_run : box314_gram150_right.bind (run signs 50 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120) = box314_gram154_run32 :=
  run_from_eq signs 32 18 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120 box314_gram154_run0_eq (box314_gram154_run32_eq)

def box314_gram154 : Tree 12 := .close 50 0x652161b021602150651061b9b165b0659184815454935083615365825062605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b45364537153615395439143658293b15431215082303120
theorem box314_gram154_checked : box314_gram154.checkToFrom signs ((TwelveFrame.finish placements) bounds314) box314_gram150_right = true :=
  Tree.checkToFrom_close_eq box314_gram154_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
