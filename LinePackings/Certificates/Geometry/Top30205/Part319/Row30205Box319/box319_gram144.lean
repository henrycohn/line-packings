module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

/-! # Gram and frame checks on coherence interval 319
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box319_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram136_right.bind (run signs 32 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120))).map Grid.toRows)
private def box319_gram144_run0 : Option (Grid 12) := box319_gram144_run0Rows.map Grid.ofRows
private theorem box319_gram144_run0_eq : (box319_gram136_right.bind (run signs 32 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120)) = box319_gram144_run0 := by decide +kernel

private def box319_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram144_run0.bind (run signs 18 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b9))).map Grid.toRows)
private def box319_gram144_run32 : Option (Grid 12) := box319_gram144_run32Rows.map Grid.ofRows
private theorem box319_gram144_run32_eq : (box319_gram144_run0.bind (run signs 18 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b9)) = box319_gram144_run32 := by decide +kernel

private theorem box319_gram144_run : box319_gram136_right.bind (run signs 50 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120) = box319_gram144_run32 :=
  run_from_eq signs 32 18 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120 box319_gram144_run0_eq (box319_gram144_run32_eq)

def box319_gram144 : Tree 12 := .close 50 0x51b995b691b6b1966195b165918481545493915361539543658254318230312065b961b921b943b898b695b685b693b692b682b632b693a6b496b286a376b175b2659184a964325476b365b386537653b453645381537153954365825431215082303120
theorem box319_gram144_checked : box319_gram144.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram136_right = true :=
  Tree.checkToFrom_close_eq box319_gram144_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
