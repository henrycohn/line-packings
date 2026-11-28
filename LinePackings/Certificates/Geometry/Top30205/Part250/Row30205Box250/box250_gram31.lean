module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part250.Row30205Box250.Bounds

/-! # Gram and frame checks on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram30_left.bind (run signs 32 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b210821082ba61ba60ba60b9a9b698b685b6a3b692b632b681b631b690b6b296a1962196b096ba86a586a286b165a894918476b365b361b3b2a0ba70a970983092303120))).map Grid.toRows)
private def box250_gram31_run0 : Option (Grid 12) := box250_gram31_run0Rows.map Grid.ofRows
private theorem box250_gram31_run0_eq : (box250_gram30_left.bind (run signs 32 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b210821082ba61ba60ba60b9a9b698b685b6a3b692b632b681b631b690b6b296a1962196b096ba86a586a286b165a894918476b365b361b3b2a0ba70a970983092303120)) = box250_gram31_run0 := by decide +kernel

private def box250_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram31_run0.bind (run signs 26 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b2108210))).map Grid.toRows)
private def box250_gram31_run32 : Option (Grid 12) := box250_gram31_run32Rows.map Grid.ofRows
private theorem box250_gram31_run32_eq : (box250_gram31_run0.bind (run signs 26 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b2108210)) = box250_gram31_run32 := by decide +kernel

private theorem box250_gram31_run : box250_gram30_left.bind (run signs 58 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b210821082ba61ba60ba60b9a9b698b685b6a3b692b632b681b631b690b6b296a1962196b096ba86a586a286b165a894918476b365b361b3b2a0ba70a970983092303120) = box250_gram31_run32 :=
  run_from_eq signs 32 26 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b210821082ba61ba60ba60b9a9b698b685b6a3b692b632b681b631b690b6b296a1962196b096ba86a586a286b165a894918476b365b361b3b2a0ba70a970983092303120 box250_gram31_run0_eq (box250_gram31_run32_eq)

def box250_gram31 : Tree 12 := .close 58 0xba70ba20a0b6b296a286ba75a894b0838673a5637063865360b29862b062b361a051a341b631a531653161b076a03120b210821082ba61ba60ba60b9a9b698b685b6a3b692b632b681b631b690b6b296a1962196b096ba86a586a286b165a894918476b365b361b3b2a0ba70a970983092303120
theorem box250_gram31_checked : box250_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds250) box250_gram30_left = true :=
  Tree.checkToFrom_close_eq box250_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
