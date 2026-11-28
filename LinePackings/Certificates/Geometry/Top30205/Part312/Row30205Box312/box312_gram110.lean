module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part312.Row30205Box312.Bounds

/-! # Gram and frame checks on coherence interval 312
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box312_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box312_gram102_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120))).map Grid.toRows)
private def box312_gram110_run0 : Option (Grid 12) := box312_gram110_run0Rows.map Grid.ofRows
private theorem box312_gram110_run0_eq : (box312_gram102_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120)) = box312_gram110_run0 := by decide +kernel

private theorem box312_gram110_run : box312_gram102_right.bind (run signs 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120) = box312_gram110_run0 :=
  box312_gram110_run0_eq

def box312_gram110 : Tree 12 := .close 17 0x30646052405165b964b954b943b895b6b49665b3b453645395436582543182303120
theorem box312_gram110_checked : box312_gram110.checkToFrom signs ((TwelveFrame.finish placements) bounds312) box312_gram102_right = true :=
  Tree.checkToFrom_close_eq box312_gram110_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
