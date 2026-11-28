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

private def box318_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box318_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120))).map Grid.toRows)
private def box318_gram52_run0 : Option (Grid 12) := box318_gram52_run0Rows.map Grid.ofRows
private theorem box318_gram52_run0_eq : (box318_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120)) = box318_gram52_run0 := by decide +kernel

private theorem box318_gram52_run : box318_gram51_left.bind (run signs 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120) = box318_gram52_run0 :=
  box318_gram52_run0_eq

def box318_gram52 : Tree 12 := .close 20 0x7063765370b260b26582821085b682b681b621b6b296b28672b5b17565b361b37153658282303120
theorem box318_gram52_checked : box318_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds318) box318_gram51_left = true :=
  Tree.checkToFrom_close_eq box318_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
