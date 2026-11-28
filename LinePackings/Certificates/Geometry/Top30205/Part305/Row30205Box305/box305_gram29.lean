module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part305.Row30205Box305.Bounds

/-! # Gram and frame checks on coherence interval 305
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box305_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box305_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230))).map Grid.toRows)
private def box305_gram29_run0 : Option (Grid 12) := box305_gram29_run0Rows.map Grid.ofRows
private theorem box305_gram29_run0_eq : (box305_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230)) = box305_gram29_run0 := by decide +kernel

private theorem box305_gram29_run : box305_gram28_left.bind (run signs 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230) = box305_gram29_run0 :=
  box305_gram29_run0_eq

def box305_gram29 : Tree 12 := .close 16 0x605360b250b26582823085b682b632b6b29632b5b26565b38673765365828230
theorem box305_gram29_checked : box305_gram29.checkToFrom signs ((TwelveFrame.finish placements) bounds305) box305_gram28_left = true :=
  Tree.checkToFrom_close_eq box305_gram29_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
