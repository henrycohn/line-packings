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

private def box232_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box232_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230))).map Grid.toRows)
private def box232_gram32_run0 : Option (Grid 12) := box232_gram32_run0Rows.map Grid.ofRows
private theorem box232_gram32_run0_eq : (box232_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230)) = box232_gram32_run0 := by decide +kernel

private theorem box232_gram32_run : box232_gram2_right.bind (run signs 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230) = box232_gram32_run0 :=
  box232_gram32_run0_eq

def box232_gram32 : Tree 12 := .close 14 0x80535062605253b785b6b3a665b360b3b083867386536582b3918230
theorem box232_gram32_checked : box232_gram32.checkToFrom signs ((TwelveFrame.finish placements) bounds232) box232_gram2_right = true :=
  Tree.checkToFrom_close_eq box232_gram32_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
