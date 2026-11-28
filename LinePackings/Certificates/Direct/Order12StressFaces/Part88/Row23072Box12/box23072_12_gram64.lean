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
private def box23072_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_12_gram63_left.bind (run row23072Orientation.signs 26 0x50315021215021305320321021b5b2615021b160215021306120321021536052b0515021215021305320321065b2b25150212150))).map Grid.toRows)
private def box23072_12_gram64_run0 : Option (Grid 12) := box23072_12_gram64_run0Rows.map Grid.ofRows
private theorem box23072_12_gram64_run0_eq : (box23072_12_gram63_left.bind (run row23072Orientation.signs 26 0x50315021215021305320321021b5b2615021b160215021306120321021536052b0515021215021305320321065b2b25150212150)) = box23072_12_gram64_run0 := by decide +kernel

private theorem box23072_12_gram64_run : box23072_12_gram63_left.bind (run row23072Orientation.signs 26 0x50315021215021305320321021b5b2615021b160215021306120321021536052b0515021215021305320321065b2b25150212150) = box23072_12_gram64_run0 :=
  box23072_12_gram64_run0_eq

def box23072_12_gram64 : Tree 12 := .close 26 0x50315021215021305320321021b5b2615021b160215021306120321021536052b0515021215021305320321065b2b25150212150
theorem box23072_12_gram64_checked : box23072_12_gram64.checkToFrom row23072Orientation.signs (fun _ => false) box23072_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box23072_12_gram64_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
