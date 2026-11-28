module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part232.Row30205Box232.Bounds

/-! # Gram and frame checks on coherence interval 232
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box232_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram52_right.bind (run signs 8 0x5341312054b943b895b6b49665b36453))).map Grid.toRows)
private def box232_gram54_run0 : Option (Grid 12) := box232_gram54_run0Rows.map Grid.ofRows
private theorem box232_gram54_run0_eq : (box232_gram52_right.bind (run signs 8 0x5341312054b943b895b6b49665b36453)) = box232_gram54_run0 := by decide +kernel

private theorem box232_gram54_run : box232_gram52_right.bind (run signs 8 0x5341312054b943b895b6b49665b36453) = box232_gram54_run0 :=
  box232_gram54_run0_eq

def box232_gram54 : Tree 12 := .close 8 0x5341312054b943b895b6b49665b36453
theorem box232_gram54_checked : box232_gram54.checkToFrom signs ((TwelveFrame.finish placements) bounds232) box232_gram52_right = true :=
  Tree.checkToFrom_close_eq box232_gram54_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
