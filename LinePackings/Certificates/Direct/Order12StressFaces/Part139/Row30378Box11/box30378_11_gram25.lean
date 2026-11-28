module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box11.Bounds

/-! # Gram checks for row 30378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram11_right.bind (run row30378Orientation.signs 32 0x70a6a0967096a08697837083605265ba87b9a098a6b796b798a7ba979086809350939783506298ba87ba65bab7a965a9a5b853b8b3a8a9b798b7a6b796b7b3a7ba97))).map Grid.toRows)
private def box30378_11_gram25_run0 : Option (Grid 12) := box30378_11_gram25_run0Rows.map Grid.ofRows
private theorem box30378_11_gram25_run0_eq : (box30378_11_gram11_right.bind (run row30378Orientation.signs 32 0x70a6a0967096a08697837083605265ba87b9a098a6b796b798a7ba979086809350939783506298ba87ba65bab7a965a9a5b853b8b3a8a9b798b7a6b796b7b3a7ba97)) = box30378_11_gram25_run0 := by decide +kernel

private def box30378_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_11_gram25_run0.bind (run row30378Orientation.signs 1 0x70a6))).map Grid.toRows)
private def box30378_11_gram25_run32 : Option (Grid 12) := box30378_11_gram25_run32Rows.map Grid.ofRows
private theorem box30378_11_gram25_run32_eq : (box30378_11_gram25_run0.bind (run row30378Orientation.signs 1 0x70a6)) = box30378_11_gram25_run32 := by decide +kernel

private theorem box30378_11_gram25_run : box30378_11_gram11_right.bind (run row30378Orientation.signs 33 0x70a6a0967096a08697837083605265ba87b9a098a6b796b798a7ba979086809350939783506298ba87ba65bab7a965a9a5b853b8b3a8a9b798b7a6b796b7b3a7ba97) = box30378_11_gram25_run32 :=
  run_from_eq row30378Orientation.signs 32 1 0x70a6a0967096a08697837083605265ba87b9a098a6b796b798a7ba979086809350939783506298ba87ba65bab7a965a9a5b853b8b3a8a9b798b7a6b796b7b3a7ba97 box30378_11_gram25_run0_eq (box30378_11_gram25_run32_eq)

def box30378_11_gram25 : Tree 12 := .close 33 0x70a6a0967096a08697837083605265ba87b9a098a6b796b798a7ba979086809350939783506298ba87ba65bab7a965a9a5b853b8b3a8a9b798b7a6b796b7b3a7ba97
theorem box30378_11_gram25_checked : box30378_11_gram25.checkToFrom row30378Orientation.signs (fun _ => false) box30378_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box30378_11_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
