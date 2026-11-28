module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram21_right.bind (run row6980Orientation.signs 7 0x6321213061203210217561737152))).map Grid.toRows)
private def box6980_12_gram85_run0 : Option (Grid 12) := box6980_12_gram85_run0Rows.map Grid.ofRows
private theorem box6980_12_gram85_run0_eq : (box6980_12_gram21_right.bind (run row6980Orientation.signs 7 0x6321213061203210217561737152)) = box6980_12_gram85_run0 := by decide +kernel

private theorem box6980_12_gram85_run : box6980_12_gram21_right.bind (run row6980Orientation.signs 7 0x6321213061203210217561737152) = box6980_12_gram85_run0 :=
  box6980_12_gram85_run0_eq

def box6980_12_gram85 : Tree 12 := .close 7 0x6321213061203210217561737152
theorem box6980_12_gram85_checked : box6980_12_gram85.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram85_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
