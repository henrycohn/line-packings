module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram24_left.bind (run row27141Orientation.signs 32 0xa8768694a863846398b176a0762086a970a997a690a6b16560a48694a964b65484a354a3a863763298b13261a341a04186312160a640734061406410631074a6b16563a461a460a4a16470626041))).map Grid.toRows)
private def box27141_12_gram25_run0 : Option (Grid 12) := box27141_12_gram25_run0Rows.map Grid.ofRows
private theorem box27141_12_gram25_run0_eq : (box27141_12_gram24_left.bind (run row27141Orientation.signs 32 0xa8768694a863846398b176a0762086a970a997a690a6b16560a48694a964b65484a354a3a863763298b13261a341a04186312160a640734061406410631074a6b16563a461a460a4a16470626041)) = box27141_12_gram25_run0 := by decide +kernel

private def box27141_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram25_run0.bind (run row27141Orientation.signs 7 0xa8768694a863846398b176a07620))).map Grid.toRows)
private def box27141_12_gram25_run32 : Option (Grid 12) := box27141_12_gram25_run32Rows.map Grid.ofRows
private theorem box27141_12_gram25_run32_eq : (box27141_12_gram25_run0.bind (run row27141Orientation.signs 7 0xa8768694a863846398b176a07620)) = box27141_12_gram25_run32 := by decide +kernel

private theorem box27141_12_gram25_run : box27141_12_gram24_left.bind (run row27141Orientation.signs 39 0xa8768694a863846398b176a0762086a970a997a690a6b16560a48694a964b65484a354a3a863763298b13261a341a04186312160a640734061406410631074a6b16563a461a460a4a16470626041) = box27141_12_gram25_run32 :=
  run_from_eq row27141Orientation.signs 32 7 0xa8768694a863846398b176a0762086a970a997a690a6b16560a48694a964b65484a354a3a863763298b13261a341a04186312160a640734061406410631074a6b16563a461a460a4a16470626041 box27141_12_gram25_run0_eq (box27141_12_gram25_run32_eq)

def box27141_12_gram25 : Tree 12 := .close 39 0xa8768694a863846398b176a0762086a970a997a690a6b16560a48694a964b65484a354a3a863763298b13261a341a04186312160a640734061406410631074a6b16563a461a460a4a16470626041
theorem box27141_12_gram25_checked : box27141_12_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram25_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
