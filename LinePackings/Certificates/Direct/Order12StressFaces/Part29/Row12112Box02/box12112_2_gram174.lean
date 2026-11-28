module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram58_right.bind (run row12112Orientation.signs 23 0x92868692863292718296728391728632927182967283863292718231213032107283917221303210728372302130))).map Grid.toRows)
private def box12112_2_gram174_run0 : Option (Grid 12) := box12112_2_gram174_run0Rows.map Grid.ofRows
private theorem box12112_2_gram174_run0_eq : (box12112_2_gram58_right.bind (run row12112Orientation.signs 23 0x92868692863292718296728391728632927182967283863292718231213032107283917221303210728372302130)) = box12112_2_gram174_run0 := by decide +kernel

private theorem box12112_2_gram174_run : box12112_2_gram58_right.bind (run row12112Orientation.signs 23 0x92868692863292718296728391728632927182967283863292718231213032107283917221303210728372302130) = box12112_2_gram174_run0 :=
  box12112_2_gram174_run0_eq

def box12112_2_gram174 : Tree 12 := .close 23 0x92868692863292718296728391728632927182967283863292718231213032107283917221303210728372302130
theorem box12112_2_gram174_checked : box12112_2_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram174_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
