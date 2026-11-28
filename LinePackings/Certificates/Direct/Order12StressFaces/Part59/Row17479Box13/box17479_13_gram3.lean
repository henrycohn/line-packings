module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.Bounds

/-! # Gram checks for row 17479 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17479_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_13_gram2_left.bind (run row17479Orientation.signs 28 0x509660a595a0a6909560a09695b4b9a494a19460a65091a4a051403194604310a5b4a1b4ba514051b5414031431051b4b154a154b5814051))).map Grid.toRows)
private def box17479_13_gram3_run0 : Option (Grid 12) := box17479_13_gram3_run0Rows.map Grid.ofRows
private theorem box17479_13_gram3_run0_eq : (box17479_13_gram2_left.bind (run row17479Orientation.signs 28 0x509660a595a0a6909560a09695b4b9a494a19460a65091a4a051403194604310a5b4a1b4ba514051b5414031431051b4b154a154b5814051)) = box17479_13_gram3_run0 := by decide +kernel

private theorem box17479_13_gram3_run : box17479_13_gram2_left.bind (run row17479Orientation.signs 28 0x509660a595a0a6909560a09695b4b9a494a19460a65091a4a051403194604310a5b4a1b4ba514051b5414031431051b4b154a154b5814051) = box17479_13_gram3_run0 :=
  box17479_13_gram3_run0_eq

def box17479_13_gram3 : Tree 12 := .close 28 0x509660a595a0a6909560a09695b4b9a494a19460a65091a4a051403194604310a5b4a1b4ba514051b5414031431051b4b154a154b5814051
theorem box17479_13_gram3_checked : box17479_13_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_13_gram3_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
