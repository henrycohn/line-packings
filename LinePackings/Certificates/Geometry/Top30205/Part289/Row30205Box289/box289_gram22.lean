module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part289.Row30205Box289.Bounds

/-! # Gram and frame checks on coherence interval 289
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box289_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box289_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230))).map Grid.toRows)
private def box289_gram22_run0 : Option (Grid 12) := box289_gram22_run0Rows.map Grid.ofRows
private theorem box289_gram22_run0_eq : (box289_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230)) = box289_gram22_run0 := by decide +kernel

private theorem box289_gram22_run : box289_gram21_left.bind (run signs 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230) = box289_gram22_run0 :=
  box289_gram22_run0_eq

def box289_gram22 : Tree 12 := .close 18 0xb07570635063765370b260b250b26582823085b682b632b6b296b28672b5865365828230
theorem box289_gram22_checked : box289_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds289) box289_gram21_left = true :=
  Tree.checkToFrom_close_eq box289_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
