module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram58_right.bind (run row12112Orientation.signs 26 0x92868692863292718231213032108296728391728632813292718296728386329271213032107283917221303210728372302130))).map Grid.toRows)
private def box12112_3_gram176_run0 : Option (Grid 12) := box12112_3_gram176_run0Rows.map Grid.ofRows
private theorem box12112_3_gram176_run0_eq : (box12112_3_gram58_right.bind (run row12112Orientation.signs 26 0x92868692863292718231213032108296728391728632813292718296728386329271213032107283917221303210728372302130)) = box12112_3_gram176_run0 := by decide +kernel

private theorem box12112_3_gram176_run : box12112_3_gram58_right.bind (run row12112Orientation.signs 26 0x92868692863292718231213032108296728391728632813292718296728386329271213032107283917221303210728372302130) = box12112_3_gram176_run0 :=
  box12112_3_gram176_run0_eq

def box12112_3_gram176 : Tree 12 := .close 26 0x92868692863292718231213032108296728391728632813292718296728386329271213032107283917221303210728372302130
theorem box12112_3_gram176_checked : box12112_3_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram176_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
