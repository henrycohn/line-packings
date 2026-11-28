module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram51_left.bind (run signs 32 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a872985297b0821042b976a8b2a872a885b753b782a7a28781b62196a28672b54285b475b165a8949184825487b385b365b3b083867387a274a26582ba70a97098308210))).map Grid.toRows)
private def box306_gram52_run0 : Option (Grid 12) := box306_gram52_run0Rows.map Grid.ofRows
private theorem box306_gram52_run0_eq : (box306_gram51_left.bind (run signs 32 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a872985297b0821042b976a8b2a872a885b753b782a7a28781b62196a28672b54285b475b165a8949184825487b385b365b3b083867387a274a26582ba70a97098308210)) = box306_gram52_run0 := by decide +kernel

private def box306_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram52_run0.bind (run signs 18 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852))).map Grid.toRows)
private def box306_gram52_run32 : Option (Grid 12) := box306_gram52_run32Rows.map Grid.ofRows
private theorem box306_gram52_run32_eq : (box306_gram52_run0.bind (run signs 18 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852)) = box306_gram52_run32 := by decide +kernel

private theorem box306_gram52_run : box306_gram51_left.bind (run signs 50 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a872985297b0821042b976a8b2a872a885b753b782a7a28781b62196a28672b54285b475b165a8949184825487b385b365b3b083867387a274a26582ba70a97098308210) = box306_gram52_run32 :=
  run_from_eq signs 32 18 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a872985297b0821042b976a8b2a872a885b753b782a7a28781b62196a28672b54285b475b165a8949184825487b385b365b3b083867387a274a26582ba70a97098308210 box306_gram52_run0_eq (box306_gram52_run32_eq)

def box306_gram52 : Tree 12 := .close 50 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a872985297b0821042b976a8b2a872a885b753b782a7a28781b62196a28672b54285b475b165a8949184825487b385b365b3b083867387a274a26582ba70a97098308210
theorem box306_gram52_checked : box306_gram52.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram51_left = true :=
  Tree.checkToFrom_close_eq box306_gram52_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
