module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part237.Row30205Box237.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part237.Row30205Box237.Bounds

/-! # Gram and frame checks on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram56_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120))).map Grid.toRows)
private def box237_gram60_run0 : Option (Grid 12) := box237_gram60_run0Rows.map Grid.ofRows
private theorem box237_gram60_run0_eq : (box237_gram56_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120)) = box237_gram60_run0 := by decide +kernel

private theorem box237_gram60_run : box237_gram56_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120) = box237_gram60_run0 :=
  box237_gram60_run0_eq

def box237_gram60 : Tree 12 := .close 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120
theorem box237_gram60_checked : box237_gram60.checkToFrom signs ((TwelveFrame.finish placements) bounds237) box237_gram56_right = true :=
  Tree.checkToFrom_close_eq box237_gram60_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
