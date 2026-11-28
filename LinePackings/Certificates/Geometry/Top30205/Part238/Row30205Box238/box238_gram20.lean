module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

/-! # Gram and frame checks on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram19_left.bind (run signs 32 0xa96464a2a962a2b0ba7064b942b9b2a892b6b296b096b286a286b47592a4a894825470836083867370638653b453804387a274a26582a872a072905240526032a0515431ba70a970983082303120))).map Grid.toRows)
private def box238_gram20_run0 : Option (Grid 12) := box238_gram20_run0Rows.map Grid.ofRows
private theorem box238_gram20_run0_eq : (box238_gram19_left.bind (run signs 32 0xa96464a2a962a2b0ba7064b942b9b2a892b6b296b096b286a286b47592a4a894825470836083867370638653b453804387a274a26582a872a072905240526032a0515431ba70a970983082303120)) = box238_gram20_run0 := by decide +kernel

private def box238_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram20_run0.bind (run signs 7 0xa96464a2a962a2b0ba7064b942b9))).map Grid.toRows)
private def box238_gram20_run32 : Option (Grid 12) := box238_gram20_run32Rows.map Grid.ofRows
private theorem box238_gram20_run32_eq : (box238_gram20_run0.bind (run signs 7 0xa96464a2a962a2b0ba7064b942b9)) = box238_gram20_run32 := by decide +kernel

private theorem box238_gram20_run : box238_gram19_left.bind (run signs 39 0xa96464a2a962a2b0ba7064b942b9b2a892b6b296b096b286a286b47592a4a894825470836083867370638653b453804387a274a26582a872a072905240526032a0515431ba70a970983082303120) = box238_gram20_run32 :=
  run_from_eq signs 32 7 0xa96464a2a962a2b0ba7064b942b9b2a892b6b296b096b286a286b47592a4a894825470836083867370638653b453804387a274a26582a872a072905240526032a0515431ba70a970983082303120 box238_gram20_run0_eq (box238_gram20_run32_eq)

def box238_gram20 : Tree 12 := .close 39 0xa96464a2a962a2b0ba7064b942b9b2a892b6b296b096b286a286b47592a4a894825470836083867370638653b453804387a274a26582a872a072905240526032a0515431ba70a970983082303120
theorem box238_gram20_checked : box238_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds238) box238_gram19_left = true :=
  Tree.checkToFrom_close_eq box238_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
