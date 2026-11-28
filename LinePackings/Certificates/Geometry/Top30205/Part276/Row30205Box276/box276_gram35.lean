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

private def box276_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram33_right.bind (run signs 32 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b365826532658673865365826052823085b632b6b2868265325476b365b360b386536582543131208210))).map Grid.toRows)
private def box276_gram35_run0 : Option (Grid 12) := box276_gram35_run0Rows.map Grid.ofRows
private theorem box276_gram35_run0_eq : (box276_gram33_right.bind (run signs 32 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b365826532658673865365826052823085b632b6b2868265325476b365b360b386536582543131208210)) = box276_gram35_run0 := by decide +kernel

private def box276_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram35_run0.bind (run signs 18 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b0835083))).map Grid.toRows)
private def box276_gram35_run32 : Option (Grid 12) := box276_gram35_run32Rows.map Grid.ofRows
private theorem box276_gram35_run32_eq : (box276_gram35_run0.bind (run signs 18 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b0835083)) = box276_gram35_run32 := by decide +kernel

private theorem box276_gram35_run : box276_gram33_right.bind (run signs 50 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b365826532658673865365826052823085b632b6b2868265325476b365b360b386536582543131208210) = box276_gram35_run32 :=
  run_from_eq signs 32 18 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b365826532658673865365826052823085b632b6b2868265325476b365b360b386536582543131208210 box276_gram35_run0_eq (box276_gram35_run32_eq)

def box276_gram35 : Tree 12 := .close 50 0x206565b360b3b0835083658250626052823053b785b6b3658265326565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b365826532658673865365826052823085b632b6b2868265325476b365b360b386536582543131208210
theorem box276_gram35_checked : box276_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds276) box276_gram33_right = true :=
  Tree.checkToFrom_close_eq box276_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
