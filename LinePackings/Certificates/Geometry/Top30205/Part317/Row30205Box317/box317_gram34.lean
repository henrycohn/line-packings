module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230))).map Grid.toRows)
private def box317_gram34_run0 : Option (Grid 12) := box317_gram34_run0Rows.map Grid.ofRows
private theorem box317_gram34_run0_eq : (box317_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230)) = box317_gram34_run0 := by decide +kernel

private theorem box317_gram34_run : box317_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230) = box317_gram34_run0 :=
  box317_gram34_run0_eq

def box317_gram34 : Tree 12 := .close 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230
theorem box317_gram34_checked : box317_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram33_left = true :=
  Tree.checkToFrom_close_eq box317_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
