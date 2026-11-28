module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part263.Row30205Box263.Bounds

/-! # Gram and frame checks on coherence interval 263
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box263_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram21_left.bind (run signs 20 0x20b7b29672b57063765370b260b26582b062823085b692b682b632b6b296b28672b5865365828230))).map Grid.toRows)
private def box263_gram22_run0 : Option (Grid 12) := box263_gram22_run0Rows.map Grid.ofRows
private theorem box263_gram22_run0_eq : (box263_gram21_left.bind (run signs 20 0x20b7b29672b57063765370b260b26582b062823085b692b682b632b6b296b28672b5865365828230)) = box263_gram22_run0 := by decide +kernel

private theorem box263_gram22_run : box263_gram21_left.bind (run signs 20 0x20b7b29672b57063765370b260b26582b062823085b692b682b632b6b296b28672b5865365828230) = box263_gram22_run0 :=
  box263_gram22_run0_eq

def box263_gram22 : Tree 12 := .close 20 0x20b7b29672b57063765370b260b26582b062823085b692b682b632b6b296b28672b5865365828230
theorem box263_gram22_checked : box263_gram22.checkToFrom signs ((TwelveFrame.finish placements) bounds263) box263_gram21_left = true :=
  Tree.checkToFrom_close_eq box263_gram22_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
