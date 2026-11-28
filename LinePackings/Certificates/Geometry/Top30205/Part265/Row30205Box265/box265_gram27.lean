module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part265.Row30205Box265.Bounds

/-! # Gram and frame checks on coherence interval 265
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box265_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box265_gram26_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b29672b5b175b26565b361b37153658282303120))).map Grid.toRows)
private def box265_gram27_run0 : Option (Grid 12) := box265_gram27_run0Rows.map Grid.ofRows
private theorem box265_gram27_run0_eq : (box265_gram26_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b29672b5b175b26565b361b37153658282303120)) = box265_gram27_run0 := by decide +kernel

private theorem box265_gram27_run : box265_gram26_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b29672b5b175b26565b361b37153658282303120) = box265_gram27_run0 :=
  box265_gram27_run0_eq

def box265_gram27 : Tree 12 := .close 20 0x7063765370b260b26582821085b682b681b621b6b29672b5b175b26565b361b37153658282303120
theorem box265_gram27_checked : box265_gram27.checkToFrom signs ((TwelveFrame.finish placements) bounds265) box265_gram26_left = true :=
  Tree.checkToFrom_close_eq box265_gram27_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
