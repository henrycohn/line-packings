module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27136_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram26_left.bind (run row27136Orientation.signs 27 0xba53ba32ba51b198a297b2969276a974a1747692b982927121909270327097407340914074307130a19471947094a974907474837043))).map Grid.toRows)
private def box27136_11_gram27_run0 : Option (Grid 12) := box27136_11_gram27_run0Rows.map Grid.ofRows
private theorem box27136_11_gram27_run0_eq : (box27136_11_gram26_left.bind (run row27136Orientation.signs 27 0xba53ba32ba51b198a297b2969276a974a1747692b982927121909270327097407340914074307130a19471947094a974907474837043)) = box27136_11_gram27_run0 := by decide +kernel

private theorem box27136_11_gram27_run : box27136_11_gram26_left.bind (run row27136Orientation.signs 27 0xba53ba32ba51b198a297b2969276a974a1747692b982927121909270327097407340914074307130a19471947094a974907474837043) = box27136_11_gram27_run0 :=
  box27136_11_gram27_run0_eq

def box27136_11_gram27 : Tree 12 := .close 27 0xba53ba32ba51b198a297b2969276a974a1747692b982927121909270327097407340914074307130a19471947094a974907474837043
theorem box27136_11_gram27_checked : box27136_11_gram27.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram27_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
