module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230))).map Grid.toRows)
private def box312_gram29_run0 : Option (Grid 12) := box312_gram29_run0Rows.map Grid.ofRows
private theorem box312_gram29_run0_eq : (box312_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230)) = box312_gram29_run0 := by decide +kernel

private theorem box312_gram29_run : box312_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230) = box312_gram29_run0 :=
  box312_gram29_run0_eq

def box312_gram29 : Tree 12 := .close 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230
theorem box312_gram29_checked : box312_gram29.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram28_left = true :=
  Tree.checkToFrom_close_eq box312_gram29_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
