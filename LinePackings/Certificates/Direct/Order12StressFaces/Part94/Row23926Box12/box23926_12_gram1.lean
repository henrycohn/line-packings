module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Box12.Bounds

/-! # Gram checks for row 23926 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23926_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_12_gram0_left.bind (run row23926Orientation.signs 15 0x325121305320321021602130321060525021216021303210605250212150))).map Grid.toRows)
private def box23926_12_gram1_run0 : Option (Grid 12) := box23926_12_gram1_run0Rows.map Grid.ofRows
private theorem box23926_12_gram1_run0_eq : (box23926_12_gram0_left.bind (run row23926Orientation.signs 15 0x325121305320321021602130321060525021216021303210605250212150)) = box23926_12_gram1_run0 := by decide +kernel

private theorem box23926_12_gram1_run : box23926_12_gram0_left.bind (run row23926Orientation.signs 15 0x325121305320321021602130321060525021216021303210605250212150) = box23926_12_gram1_run0 :=
  box23926_12_gram1_run0_eq

def box23926_12_gram1 : Tree 12 := .close 15 0x325121305320321021602130321060525021216021303210605250212150
theorem box23926_12_gram1_checked : box23926_12_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_12_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
