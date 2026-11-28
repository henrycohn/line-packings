module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part273.Row30205Box273.Bounds

/-! # Gram and frame checks on coherence interval 273
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box273_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box273_gram33_right.bind (run signs 30 0x8053506253b785b6b36565b360b3b083b65386536582823053b785b632b6b286b36582653265867386536582823085b632b6b2868265326576b365b3))).map Grid.toRows)
private def box273_gram35_run0 : Option (Grid 12) := box273_gram35_run0Rows.map Grid.ofRows
private theorem box273_gram35_run0_eq : (box273_gram33_right.bind (run signs 30 0x8053506253b785b6b36565b360b3b083b65386536582823053b785b632b6b286b36582653265867386536582823085b632b6b2868265326576b365b3)) = box273_gram35_run0 := by decide +kernel

private theorem box273_gram35_run : box273_gram33_right.bind (run signs 30 0x8053506253b785b6b36565b360b3b083b65386536582823053b785b632b6b286b36582653265867386536582823085b632b6b2868265326576b365b3) = box273_gram35_run0 :=
  box273_gram35_run0_eq

def box273_gram35 : Tree 12 := .close 30 0x8053506253b785b6b36565b360b3b083b65386536582823053b785b632b6b286b36582653265867386536582823085b632b6b2868265326576b365b3
theorem box273_gram35_checked : box273_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds273) box273_gram33_right = true :=
  Tree.checkToFrom_close_eq box273_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
