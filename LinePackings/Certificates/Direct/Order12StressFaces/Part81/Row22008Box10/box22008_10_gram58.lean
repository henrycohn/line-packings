module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box10.Bounds

/-! # Gram checks for row 22008 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_10_gram0_right.bind (run row22008Orientation.signs 8 0x31b5b175712071b82153703221303210))).map Grid.toRows)
private def box22008_10_gram58_run0 : Option (Grid 12) := box22008_10_gram58_run0Rows.map Grid.ofRows
private theorem box22008_10_gram58_run0_eq : (box22008_10_gram0_right.bind (run row22008Orientation.signs 8 0x31b5b175712071b82153703221303210)) = box22008_10_gram58_run0 := by decide +kernel

private theorem box22008_10_gram58_run : box22008_10_gram0_right.bind (run row22008Orientation.signs 8 0x31b5b175712071b82153703221303210) = box22008_10_gram58_run0 :=
  box22008_10_gram58_run0_eq

def box22008_10_gram58 : Tree 12 := .close 8 0x31b5b175712071b82153703221303210
theorem box22008_10_gram58_checked : box22008_10_gram58.checkToFrom row22008Orientation.signs (fun _ => false) box22008_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_10_gram58_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
