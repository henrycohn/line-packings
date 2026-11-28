module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram80_right.bind (run row12112Orientation.signs 28 0x8296928686329271823182967283863281329271823121303210829672839172927121303210728372639172213032107283726386322130))).map Grid.toRows)
private def box12112_24_gram378_run0 : Option (Grid 12) := box12112_24_gram378_run0Rows.map Grid.ofRows
private theorem box12112_24_gram378_run0_eq : (box12112_24_gram80_right.bind (run row12112Orientation.signs 28 0x8296928686329271823182967283863281329271823121303210829672839172927121303210728372639172213032107283726386322130)) = box12112_24_gram378_run0 := by decide +kernel

private theorem box12112_24_gram378_run : box12112_24_gram80_right.bind (run row12112Orientation.signs 28 0x8296928686329271823182967283863281329271823121303210829672839172927121303210728372639172213032107283726386322130) = box12112_24_gram378_run0 :=
  box12112_24_gram378_run0_eq

def box12112_24_gram378 : Tree 12 := .close 28 0x8296928686329271823182967283863281329271823121303210829672839172927121303210728372639172213032107283726386322130
theorem box12112_24_gram378_checked : box12112_24_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram80_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram378_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
