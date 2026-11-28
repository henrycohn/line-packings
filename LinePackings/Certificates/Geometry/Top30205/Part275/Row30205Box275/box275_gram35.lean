module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part275.Row30205Box275.Bounds

/-! # Gram and frame checks on coherence interval 275
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box275_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram33_right.bind (run signs 32 0x206565b360b3b0835083658250626052823053b785b6b365826565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b36582653265867365826052823085b632b6b286826576b365b360b3))).map Grid.toRows)
private def box275_gram35_run0 : Option (Grid 12) := box275_gram35_run0Rows.map Grid.ofRows
private theorem box275_gram35_run0_eq : (box275_gram33_right.bind (run signs 32 0x206565b360b3b0835083658250626052823053b785b6b365826565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b36582653265867365826052823085b632b6b286826576b365b360b3)) = box275_gram35_run0 := by decide +kernel

private def box275_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box275_gram35_run0.bind (run signs 10 0x206565b360b3b0835083658250626052823053b7))).map Grid.toRows)
private def box275_gram35_run32 : Option (Grid 12) := box275_gram35_run32Rows.map Grid.ofRows
private theorem box275_gram35_run32_eq : (box275_gram35_run0.bind (run signs 10 0x206565b360b3b0835083658250626052823053b7)) = box275_gram35_run32 := by decide +kernel

private theorem box275_gram35_run : box275_gram33_right.bind (run signs 42 0x206565b360b3b0835083658250626052823053b785b6b365826565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b36582653265867365826052823085b632b6b286826576b365b360b3) = box275_gram35_run32 :=
  run_from_eq signs 32 10 0x206565b360b3b0835083658250626052823053b785b6b365826565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b36582653265867365826052823085b632b6b286826576b365b360b3 box275_gram35_run0_eq (box275_gram35_run32_eq)

def box275_gram35 : Tree 12 := .close 42 0x206565b360b3b0835083658250626052823053b785b6b365826565b360b3b08350838673b653865365823260823053b785b632b6b28676b5b36582653265867365826052823085b632b6b286826576b365b360b3
theorem box275_gram35_checked : box275_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds275) box275_gram33_right = true :=
  Tree.checkToFrom_close_eq box275_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
