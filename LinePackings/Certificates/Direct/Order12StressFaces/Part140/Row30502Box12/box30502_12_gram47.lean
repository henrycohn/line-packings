module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram46_left.bind (run row30502Orientation.signs 19 0x8065809390839863905260526380632050868065605250866052852050868592923090757065))).map Grid.toRows)
private def box30502_12_gram47_run0 : Option (Grid 12) := box30502_12_gram47_run0Rows.map Grid.ofRows
private theorem box30502_12_gram47_run0_eq : (box30502_12_gram46_left.bind (run row30502Orientation.signs 19 0x8065809390839863905260526380632050868065605250866052852050868592923090757065)) = box30502_12_gram47_run0 := by decide +kernel

private theorem box30502_12_gram47_run : box30502_12_gram46_left.bind (run row30502Orientation.signs 19 0x8065809390839863905260526380632050868065605250866052852050868592923090757065) = box30502_12_gram47_run0 :=
  box30502_12_gram47_run0_eq

def box30502_12_gram47 : Tree 12 := .close 19 0x8065809390839863905260526380632050868065605250866052852050868592923090757065
theorem box30502_12_gram47_checked : box30502_12_gram47.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram46_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram47_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
