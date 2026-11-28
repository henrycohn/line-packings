module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part307.Row30205Box307.Bounds

/-! # Gram and frame checks on coherence interval 307
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box307_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram122_right.bind (run signs 32 0x651061b9b165918481545493508361536582605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b453645371536153954391436582543182303120))).map Grid.toRows)
private def box307_gram126_run0 : Option (Grid 12) := box307_gram126_run0Rows.map Grid.ofRows
private theorem box307_gram126_run0_eq : (box307_gram122_right.bind (run signs 32 0x651061b9b165918481545493508361536582605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b453645371536153954391436582543182303120)) = box307_gram126_run0 := by decide +kernel

private def box307_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box307_gram126_run0.bind (run signs 10 0x651061b9b1659184815454935083615365826052))).map Grid.toRows)
private def box307_gram126_run32 : Option (Grid 12) := box307_gram126_run32Rows.map Grid.ofRows
private theorem box307_gram126_run32_eq : (box307_gram126_run0.bind (run signs 10 0x651061b9b1659184815454935083615365826052)) = box307_gram126_run32 := by decide +kernel

private theorem box307_gram126_run : box307_gram122_right.bind (run signs 42 0x651061b9b165918481545493508361536582605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b453645371536153954391436582543182303120) = box307_gram126_run32 :=
  run_from_eq signs 32 10 0x651061b9b165918481545493508361536582605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b453645371536153954391436582543182303120 box307_gram126_run0_eq (box307_gram126_run32_eq)

def box307_gram126 : Tree 12 := .close 42 0x651061b9b165918481545493508361536582605293b1605154318230312065b961b943b898b695b685b693b632b6b4962196b286b17561a491848254325465b3b453645371536153954391436582543182303120
theorem box307_gram126_checked : box307_gram126.checkToFrom signs ((TwelveFrame.finish placements) bounds307) box307_gram122_right = true :=
  Tree.checkToFrom_close_eq box307_gram126_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
