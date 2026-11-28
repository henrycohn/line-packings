module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram36_right.bind (run row11663Orientation.signs 7 0x93b6938696b39386968363b793b6))).map Grid.toRows)
private def box11663_15_gram182_run0 : Option (Grid 12) := box11663_15_gram182_run0Rows.map Grid.ofRows
private theorem box11663_15_gram182_run0_eq : (box11663_15_gram36_right.bind (run row11663Orientation.signs 7 0x93b6938696b39386968363b793b6)) = box11663_15_gram182_run0 := by decide +kernel

private theorem box11663_15_gram182_run : box11663_15_gram36_right.bind (run row11663Orientation.signs 7 0x93b6938696b39386968363b793b6) = box11663_15_gram182_run0 :=
  box11663_15_gram182_run0_eq

def box11663_15_gram182 : Tree 12 := .close 7 0x93b6938696b39386968363b793b6
theorem box11663_15_gram182_checked : box11663_15_gram182.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram182_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
