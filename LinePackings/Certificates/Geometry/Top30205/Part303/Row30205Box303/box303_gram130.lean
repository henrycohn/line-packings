module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part303.Row30205Box303.Bounds

/-! # Gram and frame checks on coherence interval 303
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box303_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box303_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873))).map Grid.toRows)
private def box303_gram130_run0 : Option (Grid 12) := box303_gram130_run0Rows.map Grid.ofRows
private theorem box303_gram130_run0_eq : (box303_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873)) = box303_gram130_run0 := by decide +kernel

private theorem box303_gram130_run : box303_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873) = box303_gram130_run0 :=
  box303_gram130_run0_eq

def box303_gram130 : Tree 12 := .close 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873
theorem box303_gram130_checked : box303_gram130.checkToFrom signs ((TwelveFrame.finish placements) bounds303) box303_gram0_right = true :=
  Tree.checkToFrom_close_eq box303_gram130_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
