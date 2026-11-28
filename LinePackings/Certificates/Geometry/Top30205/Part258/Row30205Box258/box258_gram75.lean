module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part258.Row30205Box258.Bounds

/-! # Gram and frame checks on coherence interval 258
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box258_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box258_gram74_left.bind (run signs 5 0x635232b6b296926565b3))).map Grid.toRows)
private def box258_gram75_run0 : Option (Grid 12) := box258_gram75_run0Rows.map Grid.ofRows
private theorem box258_gram75_run0_eq : (box258_gram74_left.bind (run signs 5 0x635232b6b296926565b3)) = box258_gram75_run0 := by decide +kernel

private theorem box258_gram75_run : box258_gram74_left.bind (run signs 5 0x635232b6b296926565b3) = box258_gram75_run0 :=
  box258_gram75_run0_eq

def box258_gram75 : Tree 12 := .close 5 0x635232b6b296926565b3
theorem box258_gram75_checked : box258_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds258) box258_gram74_left = true :=
  Tree.checkToFrom_close_eq box258_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
