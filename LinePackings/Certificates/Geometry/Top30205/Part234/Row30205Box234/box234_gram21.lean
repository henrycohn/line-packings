module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram20_left.bind (run signs 26 0xba60b62060ba60b990b6b296b096ba8692b5a89460b386738653954365829052b091a05165315431b2a0ba70a970983031208210))).map Grid.toRows)
private def box234_gram21_run0 : Option (Grid 12) := box234_gram21_run0Rows.map Grid.ofRows
private theorem box234_gram21_run0_eq : (box234_gram20_left.bind (run signs 26 0xba60b62060ba60b990b6b296b096ba8692b5a89460b386738653954365829052b091a05165315431b2a0ba70a970983031208210)) = box234_gram21_run0 := by decide +kernel

private theorem box234_gram21_run : box234_gram20_left.bind (run signs 26 0xba60b62060ba60b990b6b296b096ba8692b5a89460b386738653954365829052b091a05165315431b2a0ba70a970983031208210) = box234_gram21_run0 :=
  box234_gram21_run0_eq

def box234_gram21 : Tree 12 := .close 26 0xba60b62060ba60b990b6b296b096ba8692b5a89460b386738653954365829052b091a05165315431b2a0ba70a970983031208210
theorem box234_gram21_checked : box234_gram21.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram20_left = true :=
  Tree.checkToFrom_close_eq box234_gram21_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
