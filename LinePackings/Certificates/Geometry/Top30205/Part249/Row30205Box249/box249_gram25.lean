module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part249.Row30205Box249.Bounds

/-! # Gram and frame checks on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram24_left.bind (run signs 23 0xba70ba20a0b6b296a286a89486737063865370b260b265829862b06260b1a05192b682b6b296a586b28676b365b3))).map Grid.toRows)
private def box249_gram25_run0 : Option (Grid 12) := box249_gram25_run0Rows.map Grid.ofRows
private theorem box249_gram25_run0_eq : (box249_gram24_left.bind (run signs 23 0xba70ba20a0b6b296a286a89486737063865370b260b265829862b06260b1a05192b682b6b296a586b28676b365b3)) = box249_gram25_run0 := by decide +kernel

private theorem box249_gram25_run : box249_gram24_left.bind (run signs 23 0xba70ba20a0b6b296a286a89486737063865370b260b265829862b06260b1a05192b682b6b296a586b28676b365b3) = box249_gram25_run0 :=
  box249_gram25_run0_eq

def box249_gram25 : Tree 12 := .close 23 0xba70ba20a0b6b296a286a89486737063865370b260b265829862b06260b1a05192b682b6b296a586b28676b365b3
theorem box249_gram25_checked : box249_gram25.checkToFrom signs ((TwelveFrame.finish placements) bounds249) box249_gram24_left = true :=
  Tree.checkToFrom_close_eq box249_gram25_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
