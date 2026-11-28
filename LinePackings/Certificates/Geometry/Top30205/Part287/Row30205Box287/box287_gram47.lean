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

private def box287_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram45_right.bind (run signs 4 0x6052605165b961b9))).map Grid.toRows)
private def box287_gram47_run0 : Option (Grid 12) := box287_gram47_run0Rows.map Grid.ofRows
private theorem box287_gram47_run0_eq : (box287_gram45_right.bind (run signs 4 0x6052605165b961b9)) = box287_gram47_run0 := by decide +kernel

private theorem box287_gram47_run : box287_gram45_right.bind (run signs 4 0x6052605165b961b9) = box287_gram47_run0 :=
  box287_gram47_run0_eq

def box287_gram47 : Tree 12 := .close 4 0x6052605165b961b9
theorem box287_gram47_checked : box287_gram47.checkToFrom signs ((TwelveFrame.finish placements) bounds287) box287_gram45_right = true :=
  Tree.checkToFrom_close_eq box287_gram47_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
