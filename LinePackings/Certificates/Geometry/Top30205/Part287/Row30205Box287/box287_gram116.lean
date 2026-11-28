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

private def box287_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box287_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873))).map Grid.toRows)
private def box287_gram116_run0 : Option (Grid 12) := box287_gram116_run0Rows.map Grid.ofRows
private theorem box287_gram116_run0_eq : (box287_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873)) = box287_gram116_run0 := by decide +kernel

private theorem box287_gram116_run : box287_gram0_right.bind (run signs 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873) = box287_gram116_run0 :=
  box287_gram116_run0_eq

def box287_gram116 : Tree 12 := .close 15 0xb3a5ba75a5b3ba73a563a3b853b753a7b387a387a3b5879487b3a5b39873
theorem box287_gram116_checked : box287_gram116.checkToFrom signs ((TwelveFrame.finish placements) bounds287) box287_gram0_right = true :=
  Tree.checkToFrom_close_eq box287_gram116_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
