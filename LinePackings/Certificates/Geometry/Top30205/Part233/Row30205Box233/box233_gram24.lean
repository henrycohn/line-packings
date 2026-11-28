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

private def box233_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box233_gram23_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120))).map Grid.toRows)
private def box233_gram24_run0 : Option (Grid 12) := box233_gram24_run0Rows.map Grid.ofRows
private theorem box233_gram24_run0_eq : (box233_gram23_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120)) = box233_gram24_run0 := by decide +kernel

private theorem box233_gram24_run : box233_gram23_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120) = box233_gram24_run0 :=
  box233_gram24_run0_eq

def box233_gram24 : Tree 12 := .close 13 0x821081b68265b165216585b365b361b386536153658282303120
theorem box233_gram24_checked : box233_gram24.checkToFrom signs ((TwelveFrame.finish placements) bounds233) box233_gram23_left = true :=
  Tree.checkToFrom_close_eq box233_gram24_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
