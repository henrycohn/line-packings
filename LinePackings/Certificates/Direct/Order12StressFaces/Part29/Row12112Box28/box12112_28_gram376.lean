module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram76_right.bind (run row12112Orientation.signs 13 0x8032829686328296927172839172213032107283726386322130))).map Grid.toRows)
private def box12112_28_gram376_run0 : Option (Grid 12) := box12112_28_gram376_run0Rows.map Grid.ofRows
private theorem box12112_28_gram376_run0_eq : (box12112_28_gram76_right.bind (run row12112Orientation.signs 13 0x8032829686328296927172839172213032107283726386322130)) = box12112_28_gram376_run0 := by decide +kernel

private theorem box12112_28_gram376_run : box12112_28_gram76_right.bind (run row12112Orientation.signs 13 0x8032829686328296927172839172213032107283726386322130) = box12112_28_gram376_run0 :=
  box12112_28_gram376_run0_eq

def box12112_28_gram376 : Tree 12 := .close 13 0x8032829686328296927172839172213032107283726386322130
theorem box12112_28_gram376_checked : box12112_28_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram76_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram376_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
