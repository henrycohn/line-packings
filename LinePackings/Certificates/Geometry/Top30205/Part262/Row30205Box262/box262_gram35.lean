module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part262.Row30205Box262.Bounds

/-! # Gram and frame checks on coherence interval 262
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box262_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram33_right.bind (run signs 32 0x206565b360b3b08350836582856250626052823053b732a785b632b6b286a28672b5b365b2658265a89465b360b350838673765387a26582a872b2a0ba70a97098308230))).map Grid.toRows)
private def box262_gram35_run0 : Option (Grid 12) := box262_gram35_run0Rows.map Grid.ofRows
private theorem box262_gram35_run0_eq : (box262_gram33_right.bind (run signs 32 0x206565b360b3b08350836582856250626052823053b732a785b632b6b286a28672b5b365b2658265a89465b360b350838673765387a26582a872b2a0ba70a97098308230)) = box262_gram35_run0 := by decide +kernel

private def box262_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box262_gram35_run0.bind (run signs 2 0x206565b3))).map Grid.toRows)
private def box262_gram35_run32 : Option (Grid 12) := box262_gram35_run32Rows.map Grid.ofRows
private theorem box262_gram35_run32_eq : (box262_gram35_run0.bind (run signs 2 0x206565b3)) = box262_gram35_run32 := by decide +kernel

private theorem box262_gram35_run : box262_gram33_right.bind (run signs 34 0x206565b360b3b08350836582856250626052823053b732a785b632b6b286a28672b5b365b2658265a89465b360b350838673765387a26582a872b2a0ba70a97098308230) = box262_gram35_run32 :=
  run_from_eq signs 32 2 0x206565b360b3b08350836582856250626052823053b732a785b632b6b286a28672b5b365b2658265a89465b360b350838673765387a26582a872b2a0ba70a97098308230 box262_gram35_run0_eq (box262_gram35_run32_eq)

def box262_gram35 : Tree 12 := .close 34 0x206565b360b3b08350836582856250626052823053b732a785b632b6b286a28672b5b365b2658265a89465b360b350838673765387a26582a872b2a0ba70a97098308230
theorem box262_gram35_checked : box262_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds262) box262_gram33_right = true :=
  Tree.checkToFrom_close_eq box262_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
