module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box14.Bounds

/-! # Gram checks for row 30498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram160_left.bind (run row30498Orientation.signs 32 0x7240742070ba40a642a560a4b052a05254714051504171b0ba6040a6b17554a26082647271b075ba42a642a56475b17570a2a082547171b082a0ba606072b762b05250a8b2a576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_14_gram161_run0 : Option (Grid 12) := box30498_14_gram161_run0Rows.map Grid.ofRows
private theorem box30498_14_gram161_run0_eq : (box30498_14_gram160_left.bind (run row30498Orientation.signs 32 0x7240742070ba40a642a560a4b052a05254714051504171b0ba6040a6b17554a26082647271b075ba42a642a56475b17570a2a082547171b082a0ba606072b762b05250a8b2a576a265a270a250a2a082a072)) = box30498_14_gram161_run0 := by decide +kernel

private def box30498_14_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_14_gram161_run0.bind (run row30498Orientation.signs 9 0x7240742070ba40a642a560a4b052a0525471))).map Grid.toRows)
private def box30498_14_gram161_run32 : Option (Grid 12) := box30498_14_gram161_run32Rows.map Grid.ofRows
private theorem box30498_14_gram161_run32_eq : (box30498_14_gram161_run0.bind (run row30498Orientation.signs 9 0x7240742070ba40a642a560a4b052a0525471)) = box30498_14_gram161_run32 := by decide +kernel

private theorem box30498_14_gram161_run : box30498_14_gram160_left.bind (run row30498Orientation.signs 41 0x7240742070ba40a642a560a4b052a05254714051504171b0ba6040a6b17554a26082647271b075ba42a642a56475b17570a2a082547171b082a0ba606072b762b05250a8b2a576a265a270a250a2a082a072) = box30498_14_gram161_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x7240742070ba40a642a560a4b052a05254714051504171b0ba6040a6b17554a26082647271b075ba42a642a56475b17570a2a082547171b082a0ba606072b762b05250a8b2a576a265a270a250a2a082a072 box30498_14_gram161_run0_eq (box30498_14_gram161_run32_eq)

def box30498_14_gram161 : Tree 12 := .close 41 0x7240742070ba40a642a560a4b052a05254714051504171b0ba6040a6b17554a26082647271b075ba42a642a56475b17570a2a082547171b082a0ba606072b762b05250a8b2a576a265a270a250a2a082a072
theorem box30498_14_gram161_checked : box30498_14_gram161.checkToFrom row30498Orientation.signs (fun _ => false) box30498_14_gram160_left = true :=
  Tree.checkToFrom_close_eq box30498_14_gram161_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
