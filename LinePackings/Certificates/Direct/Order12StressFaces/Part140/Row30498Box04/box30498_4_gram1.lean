module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box04.Bounds

/-! # Gram checks for row 30498 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram0_left.bind (run row30498Orientation.signs 32 0x32a7a3827032327032a7a38270323270703232a7a3823270703232a032a7a382a07232a0a280a382a082a07232a0a280a382a07232a0a280a072a280a072a280a072703232a7a382))).map Grid.toRows)
private def box30498_4_gram1_run0 : Option (Grid 12) := box30498_4_gram1_run0Rows.map Grid.ofRows
private theorem box30498_4_gram1_run0_eq : (box30498_4_gram0_left.bind (run row30498Orientation.signs 32 0x32a7a3827032327032a7a38270323270703232a7a3823270703232a032a7a382a07232a0a280a382a082a07232a0a280a382a07232a0a280a072a280a072a280a072703232a7a382)) = box30498_4_gram1_run0 := by decide +kernel

private def box30498_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram1_run0.bind (run row30498Orientation.signs 4 0x32a7a38270323270))).map Grid.toRows)
private def box30498_4_gram1_run32 : Option (Grid 12) := box30498_4_gram1_run32Rows.map Grid.ofRows
private theorem box30498_4_gram1_run32_eq : (box30498_4_gram1_run0.bind (run row30498Orientation.signs 4 0x32a7a38270323270)) = box30498_4_gram1_run32 := by decide +kernel

private theorem box30498_4_gram1_run : box30498_4_gram0_left.bind (run row30498Orientation.signs 36 0x32a7a3827032327032a7a38270323270703232a7a3823270703232a032a7a382a07232a0a280a382a082a07232a0a280a382a07232a0a280a072a280a072a280a072703232a7a382) = box30498_4_gram1_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x32a7a3827032327032a7a38270323270703232a7a3823270703232a032a7a382a07232a0a280a382a082a07232a0a280a382a07232a0a280a072a280a072a280a072703232a7a382 box30498_4_gram1_run0_eq (box30498_4_gram1_run32_eq)

private def box30498_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram1_run32 0 0 5 10 (77728040834848) false).map Grid.toRows)
private def box30498_4_gram1_left : Option (Grid 12) := box30498_4_gram1_leftRows.map Grid.ofRows
private theorem box30498_4_gram1_left_eq : splitChild? row30498Orientation.signs box30498_4_gram1_run32 0 0 5 10 (77728040834848) false = box30498_4_gram1_left := by decide +kernel

private def box30498_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_4_gram1_run32 0 0 5 10 (77728040834848) true).map Grid.toRows)
private def box30498_4_gram1_right : Option (Grid 12) := box30498_4_gram1_rightRows.map Grid.ofRows
private theorem box30498_4_gram1_right_eq : splitChild? row30498Orientation.signs box30498_4_gram1_run32 0 0 5 10 (77728040834848) true = box30498_4_gram1_right := by decide +kernel

private def box30498_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram1_left.bind (run row30498Orientation.signs 5 0x732032a7a38270323270))).map Grid.toRows)
private def box30498_4_gram2_run0 : Option (Grid 12) := box30498_4_gram2_run0Rows.map Grid.ofRows
private theorem box30498_4_gram2_run0_eq : (box30498_4_gram1_left.bind (run row30498Orientation.signs 5 0x732032a7a38270323270)) = box30498_4_gram2_run0 := by decide +kernel

private theorem box30498_4_gram2_run : box30498_4_gram1_left.bind (run row30498Orientation.signs 5 0x732032a7a38270323270) = box30498_4_gram2_run0 :=
  box30498_4_gram2_run0_eq

def box30498_4_gram2 : Tree 12 := .close 5 0x732032a7a38270323270
private theorem box30498_4_gram2_checked : box30498_4_gram2.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box30498_4_gram2_run (by decide +kernel)

private def box30498_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_4_gram1_right.bind (run row30498Orientation.signs 5 0x732032a7a38270323270))).map Grid.toRows)
private def box30498_4_gram3_run0 : Option (Grid 12) := box30498_4_gram3_run0Rows.map Grid.ofRows
private theorem box30498_4_gram3_run0_eq : (box30498_4_gram1_right.bind (run row30498Orientation.signs 5 0x732032a7a38270323270)) = box30498_4_gram3_run0 := by decide +kernel

private theorem box30498_4_gram3_run : box30498_4_gram1_right.bind (run row30498Orientation.signs 5 0x732032a7a38270323270) = box30498_4_gram3_run0 :=
  box30498_4_gram3_run0_eq

def box30498_4_gram3 : Tree 12 := .close 5 0x732032a7a38270323270
private theorem box30498_4_gram3_checked : box30498_4_gram3.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30498_4_gram3_run (by decide +kernel)

def box30498_4_gram1 : Tree 12 := .split 36 0x32a7a3827032327032a7a38270323270703232a7a3823270703232a032a7a382a07232a0a280a382a082a07232a0a280a382a07232a0a280a072a280a072a280a072703232a7a382 5 10 (77728040834848) box30498_4_gram2 box30498_4_gram3
theorem box30498_4_gram1_checked : box30498_4_gram1.checkToFrom row30498Orientation.signs (fun _ => false) box30498_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30498_4_gram1_run box30498_4_gram1_left_eq box30498_4_gram1_right_eq box30498_4_gram2_checked box30498_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
