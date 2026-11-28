module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part294.Row30205Box294.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part294.Row30205Box294.Bounds

/-! # Gram and frame checks on coherence interval 294
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box294_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box294_gram43_left.bind (run signs 32 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a885b753b782a7a28781b693a62196a28672b542853285b475b165a894918498748254325487b385b365b3b08386737063865387a274a26582ba70a97098308210))).map Grid.toRows)
private def box294_gram44_run0 : Option (Grid 12) := box294_gram44_run0Rows.map Grid.ofRows
private theorem box294_gram44_run0_eq : (box294_gram43_left.bind (run signs 32 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a885b753b782a7a28781b693a62196a28672b542853285b475b165a894918498748254325487b385b365b3b08386737063865387a274a26582ba70a97098308210)) = box294_gram44_run0 := by decide +kernel

private def box294_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box294_gram44_run0.bind (run signs 26 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a8))).map Grid.toRows)
private def box294_gram44_run32 : Option (Grid 12) := box294_gram44_run32Rows.map Grid.ofRows
private theorem box294_gram44_run32_eq : (box294_gram44_run0.bind (run signs 26 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a8)) = box294_gram44_run32 := by decide +kernel

private theorem box294_gram44_run : box294_gram43_left.bind (run signs 58 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a885b753b782a7a28781b693a62196a28672b542853285b475b165a894918498748254325487b385b365b3b08386737063865387a274a26582ba70a97098308210) = box294_gram44_run32 :=
  run_from_eq signs 32 26 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a885b753b782a7a28781b693a62196a28672b542853285b475b165a894918498748254325487b385b365b3b08386737063865387a274a26582ba70a97098308210 box294_gram44_run0_eq (box294_gram44_run32_eq)

def box294_gram44 : Tree 12 := .close 58 0xa28787a6a286827672b5b275b265a894a97486736573765387a274a265827482a8729852953197b03120821042b976a8b2a872a885b753b782a7a28781b693a62196a28672b542853285b475b165a894918498748254325487b385b365b3b08386737063865387a274a26582ba70a97098308210
theorem box294_gram44_checked : box294_gram44.checkToFrom signs ((TwelveFrame.finish placements) bounds294) box294_gram43_left = true :=
  Tree.checkToFrom_close_eq box294_gram44_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
