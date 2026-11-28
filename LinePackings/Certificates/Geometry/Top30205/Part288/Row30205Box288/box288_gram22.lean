module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part288.Row30205Box288.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part288.Row30205Box288.Bounds

/-! # Gram and frame checks on coherence interval 288
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box288_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box288_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230))).map Grid.toRows)
private def box288_gram22_run0 : Option (Grid 12) := box288_gram22_run0Rows.map Grid.ofRows
private theorem box288_gram22_run0_eq : (box288_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230)) = box288_gram22_run0 := by decide +kernel

private theorem box288_gram22_run : box288_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230) = box288_gram22_run0 :=
  box288_gram22_run0_eq

def box288_gram22 : Tree 12 := .close 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230
theorem box288_gram22_checked : box288_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds288) box288_gram21_left = true :=
  Tree.checkToFrom_close_eq box288_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
