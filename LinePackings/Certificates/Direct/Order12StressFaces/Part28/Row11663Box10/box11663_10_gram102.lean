module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box10.Bounds

/-! # Gram checks for row 11663 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_10_gram70_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_10_gram102_run0 : Option (Grid 12) := box11663_10_gram102_run0Rows.map Grid.ofRows
private theorem box11663_10_gram102_run0_eq : (box11663_10_gram70_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8)) = box11663_10_gram102_run0 := by decide +kernel

private theorem box11663_10_gram102_run : box11663_10_gram70_right.bind (run row11663Orientation.signs 10 0xb69898b6b896b98686b996b8b89696b8b89696b8) = box11663_10_gram102_run0 :=
  box11663_10_gram102_run0_eq

def box11663_10_gram102 : Tree 12 := .close 10 0xb69898b6b896b98686b996b8b89696b8b89696b8
theorem box11663_10_gram102_checked : box11663_10_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box11663_10_gram102_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
