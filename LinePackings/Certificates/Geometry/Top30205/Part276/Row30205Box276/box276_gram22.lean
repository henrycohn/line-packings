module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

/-! # Gram and frame checks on coherence interval 276
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box276_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230))).map Grid.toRows)
private def box276_gram22_run0 : Option (Grid 12) := box276_gram22_run0Rows.map Grid.ofRows
private theorem box276_gram22_run0_eq : (box276_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230)) = box276_gram22_run0 := by decide +kernel

private theorem box276_gram22_run : box276_gram21_left.bind (run signs 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230) = box276_gram22_run0 :=
  box276_gram22_run0_eq

def box276_gram22 : Tree 12 := .close 15 0x20b5506360b250b26582b062823085b682b632b6b296b286865365828230
theorem box276_gram22_checked : box276_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds276) box276_gram21_left = true :=
  Tree.checkToFrom_close_eq box276_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
