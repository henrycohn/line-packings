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
private def box22008_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram0_right.bind (run row22008Orientation.signs 11 0xb175712071b8b186867586932153703298b121303210))).map Grid.toRows)
private def box22008_12_gram72_run0 : Option (Grid 12) := box22008_12_gram72_run0Rows.map Grid.ofRows
private theorem box22008_12_gram72_run0_eq : (box22008_12_gram0_right.bind (run row22008Orientation.signs 11 0xb175712071b8b186867586932153703298b121303210)) = box22008_12_gram72_run0 := by decide +kernel

private theorem box22008_12_gram72_run : box22008_12_gram0_right.bind (run row22008Orientation.signs 11 0xb175712071b8b186867586932153703298b121303210) = box22008_12_gram72_run0 :=
  box22008_12_gram72_run0_eq

def box22008_12_gram72 : Tree 12 := .close 11 0xb175712071b8b186867586932153703298b121303210
theorem box22008_12_gram72_checked : box22008_12_gram72.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram72_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
