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

private def box316_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram120_right.bind (run signs 32 0xb1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120))).map Grid.toRows)
private def box316_gram128_run0 : Option (Grid 12) := box316_gram128_run0Rows.map Grid.ofRows
private theorem box316_gram128_run0_eq : (box316_gram120_right.bind (run signs 32 0xb1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120)) = box316_gram128_run0 := by decide +kernel

private def box316_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram128_run0.bind (run signs 15 0xb1966195b165918481545493915361539543658254318230312065b961b9))).map Grid.toRows)
private def box316_gram128_run32 : Option (Grid 12) := box316_gram128_run32Rows.map Grid.ofRows
private theorem box316_gram128_run32_eq : (box316_gram128_run0.bind (run signs 15 0xb1966195b165918481545493915361539543658254318230312065b961b9)) = box316_gram128_run32 := by decide +kernel

private theorem box316_gram128_run : box316_gram120_right.bind (run signs 47 0xb1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120) = box316_gram128_run32 :=
  run_from_eq signs 32 15 0xb1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120 box316_gram128_run0_eq (box316_gram128_run32_eq)

def box316_gram128 : Tree 12 := .close 47 0xb1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120
theorem box316_gram128_checked : box316_gram128.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram120_right = true :=
  Tree.checkToFrom_close_eq box316_gram128_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
