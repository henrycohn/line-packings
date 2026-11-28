module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part246.Row30205Box246.Bounds

/-! # Gram and frame checks on coherence interval 246
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box246_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram22_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b621b6b296a196b096ba86a586b286a286b175a8949184825476b365b361b360b370837063815371536582a072905260b1b091a0515431ba70a970983031208210))).map Grid.toRows)
private def box246_gram23_run0 : Option (Grid 12) := box246_gram23_run0Rows.map Grid.ofRows
private theorem box246_gram23_run0_eq : (box246_gram22_left.bind (run signs 32 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b621b6b296a196b096ba86a586b286a286b175a8949184825476b365b361b360b370837063815371536582a072905260b1b091a0515431ba70a970983031208210)) = box246_gram23_run0 := by decide +kernel

private def box246_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box246_gram23_run0.bind (run signs 27 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b6))).map Grid.toRows)
private def box246_gram23_run32 : Option (Grid 12) := box246_gram23_run32Rows.map Grid.ofRows
private theorem box246_gram23_run32_eq : (box246_gram23_run0.bind (run signs 27 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b6)) = box246_gram23_run32 := by decide +kernel

private theorem box246_gram23_run : box246_gram22_left.bind (run signs 59 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b621b6b296a196b096ba86a586b286a286b175a8949184825476b365b361b360b370837063815371536582a072905260b1b091a0515431ba70a970983031208210) = box246_gram23_run32 :=
  run_from_eq signs 32 27 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b621b6b296a196b096ba86a586b286a286b175a8949184825476b365b361b360b370837063815371536582a072905260b1b091a0515431ba70a970983031208210 box246_gram23_run0_eq (box246_gram23_run32_eq)

def box246_gram23 : Tree 12 := .close 59 0xba70ba20a0b6b296a286a894867370638653765360b265829862b06260b1a051a9b0b2a0ba70821061baa9b698b685b692b682b681b621b6b296a196b096ba86a586b286a286b175a8949184825476b365b361b360b370837063815371536582a072905260b1b091a0515431ba70a970983031208210
theorem box246_gram23_checked : box246_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds246) box246_gram22_left = true :=
  Tree.checkToFrom_close_eq box246_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
