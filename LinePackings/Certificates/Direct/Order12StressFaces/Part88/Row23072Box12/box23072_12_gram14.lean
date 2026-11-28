module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box12.Bounds

/-! # Gram checks for row 23072 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram13_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23072_12_gram14_run0 : Option (Grid 12) := box23072_12_gram14_run0Rows.map Grid.ofRows
private theorem box23072_12_gram14_run0_eq : (box23072_12_gram13_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150)) = box23072_12_gram14_run0 := by decide +kernel

private theorem box23072_12_gram14_run : box23072_12_gram13_left.bind (run row23072Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150) = box23072_12_gram14_run0 :=
  box23072_12_gram14_run0_eq

def box23072_12_gram14 : Tree 12 := .close 17 0x20515021215021303210502121502130321021535021215021305320321050212150
theorem box23072_12_gram14_checked : box23072_12_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram14_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
