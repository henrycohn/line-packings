module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

/-! # Gram and frame checks on coherence interval 318
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box318_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram94_right.bind (run signs 32 0x6052605165b961b9b16591845083815361539543658254318230312061b943b898b685b693b632b6b496b286b17521a491848254325465b3b45364538153715365825431215082303120))).map Grid.toRows)
private def box318_gram106_run0 : Option (Grid 12) := box318_gram106_run0Rows.map Grid.ofRows
private theorem box318_gram106_run0_eq : (box318_gram94_right.bind (run signs 32 0x6052605165b961b9b16591845083815361539543658254318230312061b943b898b685b693b632b6b496b286b17521a491848254325465b3b45364538153715365825431215082303120)) = box318_gram106_run0 := by decide +kernel

private def box318_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram106_run0.bind (run signs 5 0x6052605165b961b9b165))).map Grid.toRows)
private def box318_gram106_run32 : Option (Grid 12) := box318_gram106_run32Rows.map Grid.ofRows
private theorem box318_gram106_run32_eq : (box318_gram106_run0.bind (run signs 5 0x6052605165b961b9b165)) = box318_gram106_run32 := by decide +kernel

private theorem box318_gram106_run : box318_gram94_right.bind (run signs 37 0x6052605165b961b9b16591845083815361539543658254318230312061b943b898b685b693b632b6b496b286b17521a491848254325465b3b45364538153715365825431215082303120) = box318_gram106_run32 :=
  run_from_eq signs 32 5 0x6052605165b961b9b16591845083815361539543658254318230312061b943b898b685b693b632b6b496b286b17521a491848254325465b3b45364538153715365825431215082303120 box318_gram106_run0_eq (box318_gram106_run32_eq)

def box318_gram106 : Tree 12 := .close 37 0x6052605165b961b9b16591845083815361539543658254318230312061b943b898b685b693b632b6b496b286b17521a491848254325465b3b45364538153715365825431215082303120
theorem box318_gram106_checked : box318_gram106.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram94_right = true :=
  Tree.checkToFrom_close_eq box318_gram106_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
