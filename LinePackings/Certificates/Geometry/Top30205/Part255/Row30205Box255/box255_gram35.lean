module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part255.Row30205Box255.Bounds

/-! # Gram and frame checks on coherence interval 255
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box255_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box255_gram33_right.bind (run signs 16 0x60536582856250628652823053b785b632b6b286b3658265326565b360b36582))).map Grid.toRows)
private def box255_gram35_run0 : Option (Grid 12) := box255_gram35_run0Rows.map Grid.ofRows
private theorem box255_gram35_run0_eq : (box255_gram33_right.bind (run signs 16 0x60536582856250628652823053b785b632b6b286b3658265326565b360b36582)) = box255_gram35_run0 := by decide +kernel

private theorem box255_gram35_run : box255_gram33_right.bind (run signs 16 0x60536582856250628652823053b785b632b6b286b3658265326565b360b36582) = box255_gram35_run0 :=
  box255_gram35_run0_eq

def box255_gram35 : Tree 12 := .close 16 0x60536582856250628652823053b785b632b6b286b3658265326565b360b36582
theorem box255_gram35_checked : box255_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds255) box255_gram33_right = true :=
  Tree.checkToFrom_close_eq box255_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
