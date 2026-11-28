module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box06.Bounds

/-! # Gram checks for row 30498 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_6_gram0_left.bind (run row30498Orientation.signs 24 0x7032327032a7a3827032327032a7a382703232a032a7a382a07232a0a280a072a280a072a280a072703232a7a382a082))).map Grid.toRows)
private def box30498_6_gram1_run0 : Option (Grid 12) := box30498_6_gram1_run0Rows.map Grid.ofRows
private theorem box30498_6_gram1_run0_eq : (box30498_6_gram0_left.bind (run row30498Orientation.signs 24 0x7032327032a7a3827032327032a7a382703232a032a7a382a07232a0a280a072a280a072a280a072703232a7a382a082)) = box30498_6_gram1_run0 := by decide +kernel

private theorem box30498_6_gram1_run : box30498_6_gram0_left.bind (run row30498Orientation.signs 24 0x7032327032a7a3827032327032a7a382703232a032a7a382a07232a0a280a072a280a072a280a072703232a7a382a082) = box30498_6_gram1_run0 :=
  box30498_6_gram1_run0_eq

def box30498_6_gram1 : Tree 12 := .close 24 0x7032327032a7a3827032327032a7a382703232a032a7a382a07232a0a280a072a280a072a280a072703232a7a382a082
theorem box30498_6_gram1_checked : box30498_6_gram1.checkToFrom row30498Orientation.signs (fun _ => false) box30498_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box30498_6_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
