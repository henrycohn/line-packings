module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22008_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram43_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3))).map Grid.toRows)
private def box22008_12_gram71_run0 : Option (Grid 12) := box22008_12_gram71_run0Rows.map Grid.ofRows
private theorem box22008_12_gram71_run0_eq : (box22008_12_gram43_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3)) = box22008_12_gram71_run0 := by decide +kernel

private theorem box22008_12_gram71_run : box22008_12_gram43_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3) = box22008_12_gram71_run0 :=
  box22008_12_gram71_run0_eq

def box22008_12_gram71 : Tree 12 := .close 5 0x73b973b8b7a8a79898b3
theorem box22008_12_gram71_checked : box22008_12_gram71.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram71_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
