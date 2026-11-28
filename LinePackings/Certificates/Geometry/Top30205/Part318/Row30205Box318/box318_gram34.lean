module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part318.Row30205Box318.Bounds

/-! # Gram and frame checks on coherence interval 318
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box318_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230))).map Grid.toRows)
private def box318_gram34_run0 : Option (Grid 12) := box318_gram34_run0Rows.map Grid.ofRows
private theorem box318_gram34_run0_eq : (box318_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230)) = box318_gram34_run0 := by decide +kernel

private theorem box318_gram34_run : box318_gram33_left.bind (run signs 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230) = box318_gram34_run0 :=
  box318_gram34_run0_eq

def box318_gram34 : Tree 12 := .close 31 0xb096b653658290626052823085b632868265326565b35083867386536582823085b753b732b6b2868265326587b376b385b365b360b3b083865365828230
theorem box318_gram34_checked : box318_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram33_left = true :=
  Tree.checkToFrom_close_eq box318_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
