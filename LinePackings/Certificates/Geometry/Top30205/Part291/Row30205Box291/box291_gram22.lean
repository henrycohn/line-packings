module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part291.Row30205Box291.Bounds

/-! # Gram and frame checks on coherence interval 291
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box291_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box291_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230))).map Grid.toRows)
private def box291_gram22_run0 : Option (Grid 12) := box291_gram22_run0Rows.map Grid.ofRows
private theorem box291_gram22_run0_eq : (box291_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230)) = box291_gram22_run0 := by decide +kernel

private theorem box291_gram22_run : box291_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230) = box291_gram22_run0 :=
  box291_gram22_run0_eq

def box291_gram22 : Tree 12 := .close 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230
theorem box291_gram22_checked : box291_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds291) box291_gram21_left = true :=
  Tree.checkToFrom_close_eq box291_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
