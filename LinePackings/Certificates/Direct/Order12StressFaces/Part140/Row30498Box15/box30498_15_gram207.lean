module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box15.Bounds

/-! # Gram checks for row 30498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram206_left.bind (run row30498Orientation.signs 32 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a07264a0a24040a642a56472a05254714051504171b040a642a5b17554a2a082608242a66475547171b06072b762b05282a050a8b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_15_gram207_run0 : Option (Grid 12) := box30498_15_gram207_run0Rows.map Grid.ofRows
private theorem box30498_15_gram207_run0_eq : (box30498_15_gram206_left.bind (run row30498Orientation.signs 32 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a07264a0a24040a642a56472a05254714051504171b040a642a5b17554a2a082608242a66475547171b06072b762b05282a050a8b2a576a265a270a250a2a082a072)) = box30498_15_gram207_run0 := by decide +kernel

private def box30498_15_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_15_gram207_run0.bind (run row30498Orientation.signs 14 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a072))).map Grid.toRows)
private def box30498_15_gram207_run32 : Option (Grid 12) := box30498_15_gram207_run32Rows.map Grid.ofRows
private theorem box30498_15_gram207_run32_eq : (box30498_15_gram207_run0.bind (run row30498Orientation.signs 14 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a072)) = box30498_15_gram207_run32 := by decide +kernel

private theorem box30498_15_gram207_run : box30498_15_gram206_left.bind (run row30498Orientation.signs 46 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a07264a0a24040a642a56472a05254714051504171b040a642a5b17554a2a082608242a66475547171b06072b762b05282a050a8b2a576a265a270a250a2a082a072) = box30498_15_gram207_run32 :=
  run_from_eq row30498Orientation.signs 32 14 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a07264a0a24040a642a56472a05254714051504171b040a642a5b17554a2a082608242a66475547171b06072b762b05282a050a8b2a576a265a270a250a2a082a072 box30498_15_gram207_run0_eq (box30498_15_gram207_run32_eq)

def box30498_15_gram207 : Tree 12 := .close 46 0x60a4a0726072a05240515041a24042a640a660a476a254a250a2a07264a0a24040a642a56472a05254714051504171b040a642a5b17554a2a082608242a66475547171b06072b762b05282a050a8b2a576a265a270a250a2a082a072
theorem box30498_15_gram207_checked : box30498_15_gram207.checkToFrom row30498Orientation.signs (fun _ => false) box30498_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box30498_15_gram207_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
