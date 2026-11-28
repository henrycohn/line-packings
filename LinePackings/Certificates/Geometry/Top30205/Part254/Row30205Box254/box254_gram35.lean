module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part254.Row30205Box254.Bounds

/-! # Gram and frame checks on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box254_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram34_left.bind (run signs 32 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b265829862b06260b1a05121b03120821061baa9b698b685b692b682b632b681b6b296a1962196ba86a586b175b265b165a89476b365b361b37153ba70a97098303120))).map Grid.toRows)
private def box254_gram35_run0 : Option (Grid 12) := box254_gram35_run0Rows.map Grid.ofRows
private theorem box254_gram35_run0_eq : (box254_gram34_left.bind (run signs 32 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b265829862b06260b1a05121b03120821061baa9b698b685b692b682b632b681b6b296a1962196ba86a586b175b265b165a89476b365b361b37153ba70a97098303120)) = box254_gram35_run0 := by decide +kernel

private def box254_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run0.bind (run signs 23 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b26582))).map Grid.toRows)
private def box254_gram35_run32 : Option (Grid 12) := box254_gram35_run32Rows.map Grid.ofRows
private theorem box254_gram35_run32_eq : (box254_gram35_run0.bind (run signs 23 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b26582)) = box254_gram35_run32 := by decide +kernel

private theorem box254_gram35_run : box254_gram34_left.bind (run signs 55 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b265829862b06260b1a05121b03120821061baa9b698b685b692b682b632b681b6b296a1962196ba86a586b175b265b165a89476b365b361b37153ba70a97098303120) = box254_gram35_run32 :=
  run_from_eq signs 32 23 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b265829862b06260b1a05121b03120821061baa9b698b685b692b682b632b681b6b296a1962196ba86a586b175b265b165a89476b365b361b37153ba70a97098303120 box254_gram35_run0_eq (box254_gram35_run32_eq)

def box254_gram35 : Tree 12 := .close 55 0xa3623251a2b021b0ba70a320312032b6a0b6b2962196a2863265b165a89491848673706386537653615360b265829862b06260b1a05121b03120821061baa9b698b685b692b682b632b681b6b296a1962196ba86a586b175b265b165a89476b365b361b37153ba70a97098303120
theorem box254_gram35_checked : box254_gram35.checkToFrom signs ((TwelveFrame.finish placements) bounds254) box254_gram34_left = true :=
  Tree.checkToFrom_close_eq box254_gram35_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
