module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram16_left.bind (run signs 32 0xb0966073765370b260b26582906260b1b210821061ba60b985b682b6a1b681b621b690b6b296b096ba86b28672b5b175a89465b361b360b37153905260b1b0913190ba70a97098303120))).map Grid.toRows)
private def box234_gram17_run0 : Option (Grid 12) := box234_gram17_run0Rows.map Grid.ofRows
private theorem box234_gram17_run0_eq : (box234_gram16_left.bind (run signs 32 0xb0966073765370b260b26582906260b1b210821061ba60b985b682b6a1b681b621b690b6b296b096ba86b28672b5b175a89465b361b360b37153905260b1b0913190ba70a97098303120)) = box234_gram17_run0 := by decide +kernel

private def box234_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram17_run0.bind (run signs 5 0xb0966073765370b260b2))).map Grid.toRows)
private def box234_gram17_run32 : Option (Grid 12) := box234_gram17_run32Rows.map Grid.ofRows
private theorem box234_gram17_run32_eq : (box234_gram17_run0.bind (run signs 5 0xb0966073765370b260b2)) = box234_gram17_run32 := by decide +kernel

private theorem box234_gram17_run : box234_gram16_left.bind (run signs 37 0xb0966073765370b260b26582906260b1b210821061ba60b985b682b6a1b681b621b690b6b296b096ba86b28672b5b175a89465b361b360b37153905260b1b0913190ba70a97098303120) = box234_gram17_run32 :=
  run_from_eq signs 32 5 0xb0966073765370b260b26582906260b1b210821061ba60b985b682b6a1b681b621b690b6b296b096ba86b28672b5b175a89465b361b360b37153905260b1b0913190ba70a97098303120 box234_gram17_run0_eq (box234_gram17_run32_eq)

def box234_gram17 : Tree 12 := .close 37 0xb0966073765370b260b26582906260b1b210821061ba60b985b682b6a1b681b621b690b6b296b096ba86b28672b5b175a89465b361b360b37153905260b1b0913190ba70a97098303120
theorem box234_gram17_checked : box234_gram17.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram16_left = true :=
  Tree.checkToFrom_close_eq box234_gram17_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
