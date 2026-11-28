module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part240.Row30205Box240.Bounds

/-! # Gram and frame checks on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram22_left.bind (run signs 32 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a8949184867360b26582a96298629062a051a2b061b076a0b2a0ba70821061ba60ba60b985b692b682b681b621b690b6b296b096ba86a58676b365b360b3905260b1b091a051))).map Grid.toRows)
private def box240_gram23_run0 : Option (Grid 12) := box240_gram23_run0Rows.map Grid.ofRows
private theorem box240_gram23_run0_eq : (box240_gram22_left.bind (run signs 32 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a8949184867360b26582a96298629062a051a2b061b076a0b2a0ba70821061ba60ba60b985b692b682b681b621b690b6b296b096ba86a58676b365b360b3905260b1b091a051)) = box240_gram23_run0 := by decide +kernel

private def box240_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram23_run0.bind (run signs 14 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a89491848673))).map Grid.toRows)
private def box240_gram23_run32 : Option (Grid 12) := box240_gram23_run32Rows.map Grid.ofRows
private theorem box240_gram23_run32_eq : (box240_gram23_run0.bind (run signs 14 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a89491848673)) = box240_gram23_run32 := by decide +kernel

private theorem box240_gram23_run : box240_gram22_left.bind (run signs 46 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a8949184867360b26582a96298629062a051a2b061b076a0b2a0ba70821061ba60ba60b985b692b682b681b621b690b6b296b096ba86a58676b365b360b3905260b1b091a051) = box240_gram23_run32 :=
  run_from_eq signs 32 14 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a8949184867360b26582a96298629062a051a2b061b076a0b2a0ba70821061ba60ba60b985b692b682b681b621b690b6b296b096ba86a58676b365b360b3905260b1b091a051 box240_gram23_run0_eq (box240_gram23_run32_eq)

def box240_gram23 : Tree 12 := .close 46 0xb620b61061ba60ba60b990b6b296a196b096ba86b165a8949184867360b26582a96298629062a051a2b061b076a0b2a0ba70821061ba60ba60b985b692b682b681b621b690b6b296b096ba86a58676b365b360b3905260b1b091a051
theorem box240_gram23_checked : box240_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds240) box240_gram22_left = true :=
  Tree.checkToFrom_close_eq box240_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
