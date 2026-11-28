module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

/-! # Gram and frame checks on coherence interval 315
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box315_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram112_right.bind (run signs 32 0xb1966195b165918481545493915361539543658254318230312061b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b45364538153715365825431215082303120))).map Grid.toRows)
private def box315_gram120_run0 : Option (Grid 12) := box315_gram120_run0Rows.map Grid.ofRows
private theorem box315_gram120_run0_eq : (box315_gram112_right.bind (run signs 32 0xb1966195b165918481545493915361539543658254318230312061b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b45364538153715365825431215082303120)) = box315_gram120_run0 := by decide +kernel

private def box315_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram120_run0.bind (run signs 13 0xb1966195b1659184815454939153615395436582543182303120))).map Grid.toRows)
private def box315_gram120_run32 : Option (Grid 12) := box315_gram120_run32Rows.map Grid.ofRows
private theorem box315_gram120_run32_eq : (box315_gram120_run0.bind (run signs 13 0xb1966195b1659184815454939153615395436582543182303120)) = box315_gram120_run32 := by decide +kernel

private theorem box315_gram120_run : box315_gram112_right.bind (run signs 45 0xb1966195b165918481545493915361539543658254318230312061b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b45364538153715365825431215082303120) = box315_gram120_run32 :=
  run_from_eq signs 32 13 0xb1966195b165918481545493915361539543658254318230312061b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b45364538153715365825431215082303120 box315_gram120_run0_eq (box315_gram120_run32_eq)

def box315_gram120 : Tree 12 := .close 45 0xb1966195b165918481545493915361539543658254318230312061b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b45364538153715365825431215082303120
theorem box315_gram120_checked : box315_gram120.checkToFrom signs ((TwelveFrame.finish placements) bounds315) box315_gram112_right = true :=
  Tree.checkToFrom_close_eq box315_gram120_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
