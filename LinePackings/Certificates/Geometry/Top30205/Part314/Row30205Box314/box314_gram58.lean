module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part314.Row30205Box314.Bounds

/-! # Gram and frame checks on coherence interval 314
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box314_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram57_left.bind (run signs 32 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b698b685b692b682b681b621b6b296b096ba86a586b286b175a89476b365b360b370837063715361536582a072905260b1b091a05197b0ba70a970983031208210))).map Grid.toRows)
private def box314_gram58_run0 : Option (Grid 12) := box314_gram58_run0Rows.map Grid.ofRows
private theorem box314_gram58_run0_eq : (box314_gram57_left.bind (run signs 32 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b698b685b692b682b681b621b6b296b096ba86a586b286b175a89476b365b360b370837063715361536582a072905260b1b091a05197b0ba70a970983031208210)) = box314_gram58_run0 := by decide +kernel

private def box314_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box314_gram58_run0.bind (run signs 25 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b6))).map Grid.toRows)
private def box314_gram58_run32 : Option (Grid 12) := box314_gram58_run32Rows.map Grid.ofRows
private theorem box314_gram58_run32_eq : (box314_gram58_run0.bind (run signs 25 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b6)) = box314_gram58_run32 := by decide +kernel

private theorem box314_gram58_run : box314_gram57_left.bind (run signs 57 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b698b685b692b682b681b621b6b296b096ba86a586b286b175a89476b365b360b370837063715361536582a072905260b1b091a05197b0ba70a970983031208210) = box314_gram58_run32 :=
  run_from_eq signs 32 25 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b698b685b692b682b681b621b6b296b096ba86a586b286b175a89476b365b360b370837063715361536582a072905260b1b091a05197b0ba70a970983031208210 box314_gram58_run0_eq (box314_gram58_run32_eq)

def box314_gram58 : Tree 12 := .close 57 0xb75272b0b2a0ba70a0b6b296a28672b5a8947083867370638653765360b265829862b0628062a051ba70a970821060baa9b698b685b692b682b681b621b6b296b096ba86a586b286b175a89476b365b360b370837063715361536582a072905260b1b091a05197b0ba70a970983031208210
theorem box314_gram58_checked : box314_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds314) box314_gram57_left = true :=
  Tree.checkToFrom_close_eq box314_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
