module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

/-! # Gram and frame checks on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram19_left.bind (run signs 32 0xb0966083867360b2906276a0b2a0ba7060ba60b990b6b296b096ba86a28692a4a894825470836083867370638653804387a26582a872a072905240526032a0515431ba70a970983031208210))).map Grid.toRows)
private def box239_gram20_run0 : Option (Grid 12) := box239_gram20_run0Rows.map Grid.ofRows
private theorem box239_gram20_run0_eq : (box239_gram19_left.bind (run signs 32 0xb0966083867360b2906276a0b2a0ba7060ba60b990b6b296b096ba86a28692a4a894825470836083867370638653804387a26582a872a072905240526032a0515431ba70a970983031208210)) = box239_gram20_run0 := by decide +kernel

private def box239_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram20_run0.bind (run signs 6 0xb0966083867360b2906276a0))).map Grid.toRows)
private def box239_gram20_run32 : Option (Grid 12) := box239_gram20_run32Rows.map Grid.ofRows
private theorem box239_gram20_run32_eq : (box239_gram20_run0.bind (run signs 6 0xb0966083867360b2906276a0)) = box239_gram20_run32 := by decide +kernel

private theorem box239_gram20_run : box239_gram19_left.bind (run signs 38 0xb0966083867360b2906276a0b2a0ba7060ba60b990b6b296b096ba86a28692a4a894825470836083867370638653804387a26582a872a072905240526032a0515431ba70a970983031208210) = box239_gram20_run32 :=
  run_from_eq signs 32 6 0xb0966083867360b2906276a0b2a0ba7060ba60b990b6b296b096ba86a28692a4a894825470836083867370638653804387a26582a872a072905240526032a0515431ba70a970983031208210 box239_gram20_run0_eq (box239_gram20_run32_eq)

def box239_gram20 : Tree 12 := .close 38 0xb0966083867360b2906276a0b2a0ba7060ba60b990b6b296b096ba86a28692a4a894825470836083867370638653804387a26582a872a072905240526032a0515431ba70a970983031208210
theorem box239_gram20_checked : box239_gram20.checkToFrom signs ((TwelveFrame.finish placements) bounds239) box239_gram19_left = true :=
  Tree.checkToFrom_close_eq box239_gram20_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
