module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box11.Bounds

/-! # Gram checks for row 30664 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_11_gram1_right.bind (run row30664Orientation.signs 25 0x42b7b2874287827484b782b782a5b895b294a5838463985364a2b49253b943b952b963a9a2b6b596b294b953b492a6b953b9))).map Grid.toRows)
private def box30664_11_gram39_run0 : Option (Grid 12) := box30664_11_gram39_run0Rows.map Grid.ofRows
private theorem box30664_11_gram39_run0_eq : (box30664_11_gram1_right.bind (run row30664Orientation.signs 25 0x42b7b2874287827484b782b782a5b895b294a5838463985364a2b49253b943b952b963a9a2b6b596b294b953b492a6b953b9)) = box30664_11_gram39_run0 := by decide +kernel

private theorem box30664_11_gram39_run : box30664_11_gram1_right.bind (run row30664Orientation.signs 25 0x42b7b2874287827484b782b782a5b895b294a5838463985364a2b49253b943b952b963a9a2b6b596b294b953b492a6b953b9) = box30664_11_gram39_run0 :=
  box30664_11_gram39_run0_eq

def box30664_11_gram39 : Tree 12 := .close 25 0x42b7b2874287827484b782b782a5b895b294a5838463985364a2b49253b943b952b963a9a2b6b596b294b953b492a6b953b9
theorem box30664_11_gram39_checked : box30664_11_gram39.checkToFrom row30664Orientation.signs (fun _ => false) box30664_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box30664_11_gram39_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
