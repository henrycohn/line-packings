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

private def box263_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram15_right.bind (run signs 32 0xb096b6737653658290526052823076a885b753b782a785b632b6b286a28672b5a8948274325487b395b365b360b3b083508386738653745374a26582a87293b154313190a9704270983082303120))).map Grid.toRows)
private def box263_gram17_run0 : Option (Grid 12) := box263_gram17_run0Rows.map Grid.ofRows
private theorem box263_gram17_run0_eq : (box263_gram15_right.bind (run signs 32 0xb096b6737653658290526052823076a885b753b782a785b632b6b286a28672b5a8948274325487b395b365b360b3b083508386738653745374a26582a87293b154313190a9704270983082303120)) = box263_gram17_run0 := by decide +kernel

private def box263_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box263_gram17_run0.bind (run signs 7 0xb096b67376536582905260528230))).map Grid.toRows)
private def box263_gram17_run32 : Option (Grid 12) := box263_gram17_run32Rows.map Grid.ofRows
private theorem box263_gram17_run32_eq : (box263_gram17_run0.bind (run signs 7 0xb096b67376536582905260528230)) = box263_gram17_run32 := by decide +kernel

private theorem box263_gram17_run : box263_gram15_right.bind (run signs 39 0xb096b6737653658290526052823076a885b753b782a785b632b6b286a28672b5a8948274325487b395b365b360b3b083508386738653745374a26582a87293b154313190a9704270983082303120) = box263_gram17_run32 :=
  run_from_eq signs 32 7 0xb096b6737653658290526052823076a885b753b782a785b632b6b286a28672b5a8948274325487b395b365b360b3b083508386738653745374a26582a87293b154313190a9704270983082303120 box263_gram17_run0_eq (box263_gram17_run32_eq)

def box263_gram17 : Tree 12 := .close 39 0xb096b6737653658290526052823076a885b753b782a785b632b6b286a28672b5a8948274325487b395b365b360b3b083508386738653745374a26582a87293b154313190a9704270983082303120
theorem box263_gram17_checked : box263_gram17.checkToFrom signs ((TwelveFrame.finish placements) bounds263) box263_gram15_right = true :=
  Tree.checkToFrom_close_eq box263_gram17_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
