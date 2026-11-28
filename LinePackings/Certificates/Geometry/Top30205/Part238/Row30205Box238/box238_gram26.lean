module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part238.Row30205Box238.Bounds

/-! # Gram and frame checks on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram25_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120))).map Grid.toRows)
private def box238_gram26_run0 : Option (Grid 12) := box238_gram26_run0Rows.map Grid.ofRows
private theorem box238_gram26_run0_eq : (box238_gram25_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120)) = box238_gram26_run0 := by decide +kernel

private theorem box238_gram26_run : box238_gram25_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120) = box238_gram26_run0 :=
  box238_gram26_run0_eq

def box238_gram26 : Tree 12 := .close 13 0x821081b68265b165216585b365b361b386536153658282303120
theorem box238_gram26_checked : box238_gram26.checkToFrom signs ((TwelveFrame.finish placements) bounds238) box238_gram25_left = true :=
  Tree.checkToFrom_close_eq box238_gram26_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
