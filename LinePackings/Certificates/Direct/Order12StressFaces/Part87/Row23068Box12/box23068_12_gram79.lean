module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box12.Bounds

/-! # Gram checks for row 23068 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_12_gram78_left.bind (run row23068Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23068_12_gram79_run0 : Option (Grid 12) := box23068_12_gram79_run0Rows.map Grid.ofRows
private theorem box23068_12_gram79_run0_eq : (box23068_12_gram78_left.bind (run row23068Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150)) = box23068_12_gram79_run0 := by decide +kernel

private theorem box23068_12_gram79_run : box23068_12_gram78_left.bind (run row23068Orientation.signs 17 0x20515021215021303210502121502130321021535021215021305320321050212150) = box23068_12_gram79_run0 :=
  box23068_12_gram79_run0_eq

def box23068_12_gram79 : Tree 12 := .close 17 0x20515021215021303210502121502130321021535021215021305320321050212150
theorem box23068_12_gram79_checked : box23068_12_gram79.checkToFrom row23068Orientation.signs (fun _ => false) box23068_12_gram78_left = true :=
  Tree.checkToFrom_close_eq box23068_12_gram79_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
