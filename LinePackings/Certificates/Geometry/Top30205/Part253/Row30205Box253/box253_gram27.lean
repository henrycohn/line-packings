module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part253.Row30205Box253.Bounds

/-! # Gram and frame checks on coherence interval 253
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box253_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box253_gram26_left.bind (run signs 25 0x20b7b29672b5b2657063765370b260b26582821085b692b682b681b621b6b296b28672b5b17565b361b37153658282303120))).map Grid.toRows)
private def box253_gram27_run0 : Option (Grid 12) := box253_gram27_run0Rows.map Grid.ofRows
private theorem box253_gram27_run0_eq : (box253_gram26_left.bind (run signs 25 0x20b7b29672b5b2657063765370b260b26582821085b692b682b681b621b6b296b28672b5b17565b361b37153658282303120)) = box253_gram27_run0 := by decide +kernel

private theorem box253_gram27_run : box253_gram26_left.bind (run signs 25 0x20b7b29672b5b2657063765370b260b26582821085b692b682b681b621b6b296b28672b5b17565b361b37153658282303120) = box253_gram27_run0 :=
  box253_gram27_run0_eq

def box253_gram27 : Tree 12 := .close 25 0x20b7b29672b5b2657063765370b260b26582821085b692b682b681b621b6b296b28672b5b17565b361b37153658282303120
theorem box253_gram27_checked : box253_gram27.checkToFrom signs ((TwelveFrame.finish placements) bounds253) box253_gram26_left = true :=
  Tree.checkToFrom_close_eq box253_gram27_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
