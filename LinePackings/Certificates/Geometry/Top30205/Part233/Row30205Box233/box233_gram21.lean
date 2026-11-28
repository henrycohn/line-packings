module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part233.Row30205Box233.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part233.Row30205Box233.Bounds

/-! # Gram and frame checks on coherence interval 233
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box233_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram20_left.bind (run signs 9 0xb0a7b096ba86a89460b370638653a9709830))).map Grid.toRows)
private def box233_gram21_run0 : Option (Grid 12) := box233_gram21_run0Rows.map Grid.ofRows
private theorem box233_gram21_run0_eq : (box233_gram20_left.bind (run signs 9 0xb0a7b096ba86a89460b370638653a9709830)) = box233_gram21_run0 := by decide +kernel

private theorem box233_gram21_run : box233_gram20_left.bind (run signs 9 0xb0a7b096ba86a89460b370638653a9709830) = box233_gram21_run0 :=
  box233_gram21_run0_eq

def box233_gram21 : Tree 12 := .close 9 0xb0a7b096ba86a89460b370638653a9709830
theorem box233_gram21_checked : box233_gram21.checkToFrom signs ((TwelveFrame.finish placements) bounds233) box233_gram20_left = true :=
  Tree.checkToFrom_close_eq box233_gram21_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
