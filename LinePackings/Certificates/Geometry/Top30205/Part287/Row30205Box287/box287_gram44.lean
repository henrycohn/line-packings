module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part287.Row30205Box287.Bounds

/-! # Gram and frame checks on coherence interval 287
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box287_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram42_right.bind (run signs 32 0xb075708350837063805387a2506260526051823065b961b985b632b6b286a28676b572b5b265b165a89491848254325465b386738653615395436582a8725431b2a0ba70a970983031208210))).map Grid.toRows)
private def box287_gram44_run0 : Option (Grid 12) := box287_gram44_run0Rows.map Grid.ofRows
private theorem box287_gram44_run0_eq : (box287_gram42_right.bind (run signs 32 0xb075708350837063805387a2506260526051823065b961b985b632b6b286a28676b572b5b265b165a89491848254325465b386738653615395436582a8725431b2a0ba70a970983031208210)) = box287_gram44_run0 := by decide +kernel

private def box287_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram44_run0.bind (run signs 6 0xb075708350837063805387a2))).map Grid.toRows)
private def box287_gram44_run32 : Option (Grid 12) := box287_gram44_run32Rows.map Grid.ofRows
private theorem box287_gram44_run32_eq : (box287_gram44_run0.bind (run signs 6 0xb075708350837063805387a2)) = box287_gram44_run32 := by decide +kernel

private theorem box287_gram44_run : box287_gram42_right.bind (run signs 38 0xb075708350837063805387a2506260526051823065b961b985b632b6b286a28676b572b5b265b165a89491848254325465b386738653615395436582a8725431b2a0ba70a970983031208210) = box287_gram44_run32 :=
  run_from_eq signs 32 6 0xb075708350837063805387a2506260526051823065b961b985b632b6b286a28676b572b5b265b165a89491848254325465b386738653615395436582a8725431b2a0ba70a970983031208210 box287_gram44_run0_eq (box287_gram44_run32_eq)

def box287_gram44 : Tree 12 := .close 38 0xb075708350837063805387a2506260526051823065b961b985b632b6b286a28676b572b5b265b165a89491848254325465b386738653615395436582a8725431b2a0ba70a970983031208210
theorem box287_gram44_checked : box287_gram44.checkToFrom signs ((TwelveFrame.finish placements) bounds287) box287_gram42_right = true :=
  Tree.checkToFrom_close_eq box287_gram44_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
