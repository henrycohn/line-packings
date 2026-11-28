module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

/-! # Gram and frame checks on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram27_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120))).map Grid.toRows)
private def box241_gram28_run0 : Option (Grid 12) := box241_gram28_run0Rows.map Grid.ofRows
private theorem box241_gram28_run0_eq : (box241_gram27_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120)) = box241_gram28_run0 := by decide +kernel

private theorem box241_gram28_run : box241_gram27_left.bind (run signs 13 0x821081b68265b165216585b365b361b386536153658282303120) = box241_gram28_run0 :=
  box241_gram28_run0_eq

def box241_gram28 : Tree 12 := .close 13 0x821081b68265b165216585b365b361b386536153658282303120
theorem box241_gram28_checked : box241_gram28.checkToFrom signs ((TwelveFrame.finish placements) bounds241) box241_gram27_left = true :=
  Tree.checkToFrom_close_eq box241_gram28_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
