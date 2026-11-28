module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box10.Bounds

/-! # Gram checks for row 30498 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram74_left.bind (run row30498Orientation.signs 32 0x507470a2a05254714051504171b071ba40a6a15454a26472b052504142a640a642a5647554a2a08260825471541040ba42a682b5405171b0b8a0ba6064bab4976072ba62b762b05250a8b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_10_gram75_run0 : Option (Grid 12) := box30498_10_gram75_run0Rows.map Grid.ofRows
private theorem box30498_10_gram75_run0_eq : (box30498_10_gram74_left.bind (run row30498Orientation.signs 32 0x507470a2a05254714051504171b071ba40a6a15454a26472b052504142a640a642a5647554a2a08260825471541040ba42a682b5405171b0b8a0ba6064bab4976072ba62b762b05250a8b2a576a265a270a250a2a082a072)) = box30498_10_gram75_run0 := by decide +kernel

private def box30498_10_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_10_gram75_run0.bind (run row30498Orientation.signs 12 0x507470a2a05254714051504171b071ba40a6a15454a26472))).map Grid.toRows)
private def box30498_10_gram75_run32 : Option (Grid 12) := box30498_10_gram75_run32Rows.map Grid.ofRows
private theorem box30498_10_gram75_run32_eq : (box30498_10_gram75_run0.bind (run row30498Orientation.signs 12 0x507470a2a05254714051504171b071ba40a6a15454a26472)) = box30498_10_gram75_run32 := by decide +kernel

private theorem box30498_10_gram75_run : box30498_10_gram74_left.bind (run row30498Orientation.signs 44 0x507470a2a05254714051504171b071ba40a6a15454a26472b052504142a640a642a5647554a2a08260825471541040ba42a682b5405171b0b8a0ba6064bab4976072ba62b762b05250a8b2a576a265a270a250a2a082a072) = box30498_10_gram75_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x507470a2a05254714051504171b071ba40a6a15454a26472b052504142a640a642a5647554a2a08260825471541040ba42a682b5405171b0b8a0ba6064bab4976072ba62b762b05250a8b2a576a265a270a250a2a082a072 box30498_10_gram75_run0_eq (box30498_10_gram75_run32_eq)

def box30498_10_gram75 : Tree 12 := .close 44 0x507470a2a05254714051504171b071ba40a6a15454a26472b052504142a640a642a5647554a2a08260825471541040ba42a682b5405171b0b8a0ba6064bab4976072ba62b762b05250a8b2a576a265a270a250a2a082a072
theorem box30498_10_gram75_checked : box30498_10_gram75.checkToFrom row30498Orientation.signs (fun _ => false) box30498_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box30498_10_gram75_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
