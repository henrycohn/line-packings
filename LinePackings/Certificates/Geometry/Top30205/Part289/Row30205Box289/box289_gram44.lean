module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

/-! # Gram and frame checks on coherence interval 289
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box289_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram42_right.bind (run signs 22 0x6052605165b961b9b1659184508381539543658254318230312061b943b898b685b693b632b6b496b28665b3))).map Grid.toRows)
private def box289_gram44_run0 : Option (Grid 12) := box289_gram44_run0Rows.map Grid.ofRows
private theorem box289_gram44_run0_eq : (box289_gram42_right.bind (run signs 22 0x6052605165b961b9b1659184508381539543658254318230312061b943b898b685b693b632b6b496b28665b3)) = box289_gram44_run0 := by decide +kernel

private theorem box289_gram44_run : box289_gram42_right.bind (run signs 22 0x6052605165b961b9b1659184508381539543658254318230312061b943b898b685b693b632b6b496b28665b3) = box289_gram44_run0 :=
  box289_gram44_run0_eq

def box289_gram44 : Tree 12 := .close 22 0x6052605165b961b9b1659184508381539543658254318230312061b943b898b685b693b632b6b496b28665b3
theorem box289_gram44_checked : box289_gram44.checkToFrom signs ((TwelveFrame.finish placements) bounds289) box289_gram42_right = true :=
  Tree.checkToFrom_close_eq box289_gram44_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
