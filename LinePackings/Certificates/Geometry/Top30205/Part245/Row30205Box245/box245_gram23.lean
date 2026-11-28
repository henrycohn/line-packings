module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part245.Row30205Box245.Bounds

/-! # Gram and frame checks on coherence interval 245
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box245_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box245_gram22_left.bind (run signs 32 0xba70ba20a0b6b296a286a89486737063765360b265829862b062a051821060baa9b698b692b682b681b621b6b296ba86a586a89476b365b3b2a0ba70a9709830))).map Grid.toRows)
private def box245_gram23_run0 : Option (Grid 12) := box245_gram23_run0Rows.map Grid.ofRows
private theorem box245_gram23_run0_eq : (box245_gram22_left.bind (run signs 32 0xba70ba20a0b6b296a286a89486737063765360b265829862b062a051821060baa9b698b692b682b681b621b6b296ba86a586a89476b365b3b2a0ba70a9709830)) = box245_gram23_run0 := by decide +kernel

private theorem box245_gram23_run : box245_gram22_left.bind (run signs 32 0xba70ba20a0b6b296a286a89486737063765360b265829862b062a051821060baa9b698b692b682b681b621b6b296ba86a586a89476b365b3b2a0ba70a9709830) = box245_gram23_run0 :=
  box245_gram23_run0_eq

def box245_gram23 : Tree 12 := .close 32 0xba70ba20a0b6b296a286a89486737063765360b265829862b062a051821060baa9b698b692b682b681b621b6b296ba86a586a89476b365b3b2a0ba70a9709830
theorem box245_gram23_checked : box245_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds245) box245_gram22_left = true :=
  Tree.checkToFrom_close_eq box245_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
