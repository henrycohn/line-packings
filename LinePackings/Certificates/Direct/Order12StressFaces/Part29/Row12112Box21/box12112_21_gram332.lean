module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram74_right.bind (run row12112Orientation.signs 25 0x8296863292718231829672838632813292718231213032108296917286329271728391722130321072837263213032102130))).map Grid.toRows)
private def box12112_21_gram332_run0 : Option (Grid 12) := box12112_21_gram332_run0Rows.map Grid.ofRows
private theorem box12112_21_gram332_run0_eq : (box12112_21_gram74_right.bind (run row12112Orientation.signs 25 0x8296863292718231829672838632813292718231213032108296917286329271728391722130321072837263213032102130)) = box12112_21_gram332_run0 := by decide +kernel

private theorem box12112_21_gram332_run : box12112_21_gram74_right.bind (run row12112Orientation.signs 25 0x8296863292718231829672838632813292718231213032108296917286329271728391722130321072837263213032102130) = box12112_21_gram332_run0 :=
  box12112_21_gram332_run0_eq

def box12112_21_gram332 : Tree 12 := .close 25 0x8296863292718231829672838632813292718231213032108296917286329271728391722130321072837263213032102130
theorem box12112_21_gram332_checked : box12112_21_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram74_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram332_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
