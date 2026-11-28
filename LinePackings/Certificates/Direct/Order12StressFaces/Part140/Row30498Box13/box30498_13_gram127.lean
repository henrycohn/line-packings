module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram126_left.bind (run row30498Orientation.signs 25 0x60a4a0524051504140a654a26082647282a042a642a56475547171b06072b762b05250a8b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram127_run0 : Option (Grid 12) := box30498_13_gram127_run0Rows.map Grid.ofRows
private theorem box30498_13_gram127_run0_eq : (box30498_13_gram126_left.bind (run row30498Orientation.signs 25 0x60a4a0524051504140a654a26082647282a042a642a56475547171b06072b762b05250a8b2a576a265a270a250a2a082a072)) = box30498_13_gram127_run0 := by decide +kernel

private theorem box30498_13_gram127_run : box30498_13_gram126_left.bind (run row30498Orientation.signs 25 0x60a4a0524051504140a654a26082647282a042a642a56475547171b06072b762b05250a8b2a576a265a270a250a2a082a072) = box30498_13_gram127_run0 :=
  box30498_13_gram127_run0_eq

def box30498_13_gram127 : Tree 12 := .close 25 0x60a4a0524051504140a654a26082647282a042a642a56475547171b06072b762b05250a8b2a576a265a270a250a2a082a072
theorem box30498_13_gram127_checked : box30498_13_gram127.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram126_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram127_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
