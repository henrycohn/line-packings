module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

/-! # Gram and frame checks on coherence interval 315
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box315_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram138_left.bind (run signs 9 0xb296b265926565b395436582543131208210))).map Grid.toRows)
private def box315_gram139_run0 : Option (Grid 12) := box315_gram139_run0Rows.map Grid.ofRows
private theorem box315_gram139_run0_eq : (box315_gram138_left.bind (run signs 9 0xb296b265926565b395436582543131208210)) = box315_gram139_run0 := by decide +kernel

private theorem box315_gram139_run : box315_gram138_left.bind (run signs 9 0xb296b265926565b395436582543131208210) = box315_gram139_run0 :=
  box315_gram139_run0_eq

def box315_gram139 : Tree 12 := .close 9 0xb296b265926565b395436582543131208210
theorem box315_gram139_checked : box315_gram139.checkToFrom signs ((TwelveFrame.finish placements) bounds315) box315_gram138_left = true :=
  Tree.checkToFrom_close_eq box315_gram139_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
