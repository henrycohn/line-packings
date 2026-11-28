module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

/-! # Gram and frame checks on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b631b6b2966485b2659265b16585b365b361b3b493b453))).map Grid.toRows)
private def box239_gram52_run0 : Option (Grid 12) := box239_gram52_run0Rows.map Grid.ofRows
private theorem box239_gram52_run0_eq : (box239_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b631b6b2966485b2659265b16585b365b361b3b493b453)) = box239_gram52_run0 := by decide +kernel

private theorem box239_gram52_run : box239_gram48_right.bind (run signs 22 0x645265315431312061ba42b921b943b853b792b632b631b6b2966485b2659265b16585b365b361b3b493b453) = box239_gram52_run0 :=
  box239_gram52_run0_eq

def box239_gram52 : Tree 12 := .close 22 0x645265315431312061ba42b921b943b853b792b632b631b6b2966485b2659265b16585b365b361b3b493b453
theorem box239_gram52_checked : box239_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds239) box239_gram48_right = true :=
  Tree.checkToFrom_close_eq box239_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
