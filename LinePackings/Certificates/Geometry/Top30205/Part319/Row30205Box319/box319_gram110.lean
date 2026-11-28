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

private def box319_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram102_right.bind (run signs 32 0xb0757083508370637653805350626052605165b961b985b6b16591845083867361539543658254318230312065b961b943b898b685b693b632b681b6b496b286b17561a421a491848254325476b365b3b45364537153954365825431215082303120))).map Grid.toRows)
private def box319_gram110_run0 : Option (Grid 12) := box319_gram110_run0Rows.map Grid.ofRows
private theorem box319_gram110_run0_eq : (box319_gram102_right.bind (run signs 32 0xb0757083508370637653805350626052605165b961b985b6b16591845083867361539543658254318230312065b961b943b898b685b693b632b681b6b496b286b17561a421a491848254325476b365b3b45364537153954365825431215082303120)) = box319_gram110_run0 := by decide +kernel

private def box319_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram110_run0.bind (run signs 17 0xb0757083508370637653805350626052605165b961b985b6b1659184508386736153))).map Grid.toRows)
private def box319_gram110_run32 : Option (Grid 12) := box319_gram110_run32Rows.map Grid.ofRows
private theorem box319_gram110_run32_eq : (box319_gram110_run0.bind (run signs 17 0xb0757083508370637653805350626052605165b961b985b6b1659184508386736153)) = box319_gram110_run32 := by decide +kernel

private theorem box319_gram110_run : box319_gram102_right.bind (run signs 49 0xb0757083508370637653805350626052605165b961b985b6b16591845083867361539543658254318230312065b961b943b898b685b693b632b681b6b496b286b17561a421a491848254325476b365b3b45364537153954365825431215082303120) = box319_gram110_run32 :=
  run_from_eq signs 32 17 0xb0757083508370637653805350626052605165b961b985b6b16591845083867361539543658254318230312065b961b943b898b685b693b632b681b6b496b286b17561a421a491848254325476b365b3b45364537153954365825431215082303120 box319_gram110_run0_eq (box319_gram110_run32_eq)

def box319_gram110 : Tree 12 := .close 49 0xb0757083508370637653805350626052605165b961b985b6b16591845083867361539543658254318230312065b961b943b898b685b693b632b681b6b496b286b17561a421a491848254325476b365b3b45364537153954365825431215082303120
theorem box319_gram110_checked : box319_gram110.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram102_right = true :=
  Tree.checkToFrom_close_eq box319_gram110_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
