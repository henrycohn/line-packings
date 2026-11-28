module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part284.Row30205Box284.Bounds

/-! # Gram and frame checks on coherence interval 284
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box284_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box284_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230))).map Grid.toRows)
private def box284_gram22_run0 : Option (Grid 12) := box284_gram22_run0Rows.map Grid.ofRows
private theorem box284_gram22_run0_eq : (box284_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230)) = box284_gram22_run0 := by decide +kernel

private theorem box284_gram22_run : box284_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230) = box284_gram22_run0 :=
  box284_gram22_run0_eq

def box284_gram22 : Tree 12 := .close 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230
theorem box284_gram22_checked : box284_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds284) box284_gram21_left = true :=
  Tree.checkToFrom_close_eq box284_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
