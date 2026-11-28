module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box15.Bounds

/-! # Gram checks for row 23068 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_15_gram144_left.bind (run row23068Orientation.signs 20 0x50212150213032102153325153215021215021305320321021535021215021305320321050212150))).map Grid.toRows)
private def box23068_15_gram145_run0 : Option (Grid 12) := box23068_15_gram145_run0Rows.map Grid.ofRows
private theorem box23068_15_gram145_run0_eq : (box23068_15_gram144_left.bind (run row23068Orientation.signs 20 0x50212150213032102153325153215021215021305320321021535021215021305320321050212150)) = box23068_15_gram145_run0 := by decide +kernel

private theorem box23068_15_gram145_run : box23068_15_gram144_left.bind (run row23068Orientation.signs 20 0x50212150213032102153325153215021215021305320321021535021215021305320321050212150) = box23068_15_gram145_run0 :=
  box23068_15_gram145_run0_eq

def box23068_15_gram145 : Tree 12 := .close 20 0x50212150213032102153325153215021215021305320321021535021215021305320321050212150
theorem box23068_15_gram145_checked : box23068_15_gram145.checkToFrom row23068Orientation.signs (fun _ => false) box23068_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box23068_15_gram145_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
