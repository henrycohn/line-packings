module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part248.Row30205Box248.Bounds

/-! # Gram and frame checks on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box248_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram24_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70821061baa9b698b685b692b682b681b621b6b296b096ba86a586b28672b5a89476b365b3b2a0ba70a97098308210))).map Grid.toRows)
private def box248_gram25_run0 : Option (Grid 12) := box248_gram25_run0Rows.map Grid.ofRows
private theorem box248_gram25_run0_eq : (box248_gram24_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70821061baa9b698b685b692b682b681b621b6b296b096ba86a586b28672b5a89476b365b3b2a0ba70a97098308210)) = box248_gram25_run0 := by decide +kernel

private def box248_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram25_run0.bind (run signs 9 0xba70ba20a0b6b296a286a894867370638653))).map Grid.toRows)
private def box248_gram25_run32 : Option (Grid 12) := box248_gram25_run32Rows.map Grid.ofRows
private theorem box248_gram25_run32_eq : (box248_gram25_run0.bind (run signs 9 0xba70ba20a0b6b296a286a894867370638653)) = box248_gram25_run32 := by decide +kernel

private theorem box248_gram25_run : box248_gram24_left.bind (run signs 41 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70821061baa9b698b685b692b682b681b621b6b296b096ba86a586b28672b5a89476b365b3b2a0ba70a97098308210) = box248_gram25_run32 :=
  run_from_eq signs 32 9 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70821061baa9b698b685b692b682b681b621b6b296b096ba86a586b28672b5a89476b365b3b2a0ba70a97098308210 box248_gram25_run0_eq (box248_gram25_run32_eq)

def box248_gram25 : Tree 12 := .close 41 0xba70ba20a0b6b296a286a894867370638653765370b260b265829862b06260b1a051ba70821061baa9b698b685b692b682b681b621b6b296b096ba86a586b28672b5a89476b365b3b2a0ba70a97098308210
theorem box248_gram25_checked : box248_gram25.checkToFrom signs ((TwelveFrame.finish placements) bounds248) box248_gram24_left = true :=
  Tree.checkToFrom_close_eq box248_gram25_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
