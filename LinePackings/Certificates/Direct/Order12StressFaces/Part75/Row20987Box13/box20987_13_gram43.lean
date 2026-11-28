module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.Bounds

/-! # Gram checks for row 20987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram42_left.bind (run row20987Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20987_13_gram43_run0 : Option (Grid 12) := box20987_13_gram43_run0Rows.map Grid.ofRows
private theorem box20987_13_gram43_run0_eq : (box20987_13_gram42_left.bind (run row20987Orientation.signs 3 0x754171407130)) = box20987_13_gram43_run0 := by decide +kernel

private theorem box20987_13_gram43_run : box20987_13_gram42_left.bind (run row20987Orientation.signs 3 0x754171407130) = box20987_13_gram43_run0 :=
  box20987_13_gram43_run0_eq

def box20987_13_gram43 : Tree 12 := .close 3 0x754171407130
theorem box20987_13_gram43_checked : box20987_13_gram43.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box20987_13_gram43_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
