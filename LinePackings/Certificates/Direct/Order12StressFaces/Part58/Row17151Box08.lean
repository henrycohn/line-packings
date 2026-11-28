module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17151_8_start : Option (Grid 12) := box17151_8_startRows.map Grid.ofRows
private theorem box17151_8_start_eq : (some (angleStart row17151Pattern row17151Cuts (207851678114774, 208221114021707))) = box17151_8_start := by decide +kernel

private def box17151_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_8_start.bind (run row17151Orientation.signs 17 0x4021214074a6428676a484b2402174a6428676a484b274a6428670828462764282b6))).map Grid.toRows)
private def box17151_8_gram0_run0 : Option (Grid 12) := box17151_8_gram0_run0Rows.map Grid.ofRows
private theorem box17151_8_gram0_run0_eq : (box17151_8_start.bind (run row17151Orientation.signs 17 0x4021214074a6428676a484b2402174a6428676a484b274a6428670828462764282b6)) = box17151_8_gram0_run0 := by decide +kernel

private theorem box17151_8_gram0_run : box17151_8_start.bind (run row17151Orientation.signs 17 0x4021214074a6428676a484b2402174a6428676a484b274a6428670828462764282b6) = box17151_8_gram0_run0 :=
  box17151_8_gram0_run0_eq

private def box17151_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_8_gram0_run0 0 0 2 9 (-119144605669814) false).map Grid.toRows)
private def box17151_8_gram0_left : Option (Grid 12) := box17151_8_gram0_leftRows.map Grid.ofRows
private theorem box17151_8_gram0_left_eq : splitChild? row17151Orientation.signs box17151_8_gram0_run0 0 0 2 9 (-119144605669814) false = box17151_8_gram0_left := by decide +kernel

private def box17151_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_8_gram0_run0 0 0 2 9 (-119144605669814) true).map Grid.toRows)
private def box17151_8_gram0_right : Option (Grid 12) := box17151_8_gram0_rightRows.map Grid.ofRows
private theorem box17151_8_gram0_right_eq : splitChild? row17151Orientation.signs box17151_8_gram0_run0 0 0 2 9 (-119144605669814) true = box17151_8_gram0_right := by decide +kernel

private def box17151_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_8_gram0_left.bind (run row17151Orientation.signs 32 0xa874a86474834382846286427342843243104210321074a9219840a62184a06481939182403191a094604310a097a094928370924382a072407274a93298a29794b692837092b9823290))).map Grid.toRows)
private def box17151_8_gram1_run0 : Option (Grid 12) := box17151_8_gram1_run0Rows.map Grid.ofRows
private theorem box17151_8_gram1_run0_eq : (box17151_8_gram0_left.bind (run row17151Orientation.signs 32 0xa874a86474834382846286427342843243104210321074a9219840a62184a06481939182403191a094604310a097a094928370924382a072407274a93298a29794b692837092b9823290)) = box17151_8_gram1_run0 := by decide +kernel

private def box17151_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_8_gram1_run0.bind (run row17151Orientation.signs 5 0xa874a864748343828462))).map Grid.toRows)
private def box17151_8_gram1_run32 : Option (Grid 12) := box17151_8_gram1_run32Rows.map Grid.ofRows
private theorem box17151_8_gram1_run32_eq : (box17151_8_gram1_run0.bind (run row17151Orientation.signs 5 0xa874a864748343828462)) = box17151_8_gram1_run32 := by decide +kernel

private theorem box17151_8_gram1_run : box17151_8_gram0_left.bind (run row17151Orientation.signs 37 0xa874a86474834382846286427342843243104210321074a9219840a62184a06481939182403191a094604310a097a094928370924382a072407274a93298a29794b692837092b9823290) = box17151_8_gram1_run32 :=
  run_from_eq row17151Orientation.signs 32 5 0xa874a86474834382846286427342843243104210321074a9219840a62184a06481939182403191a094604310a097a094928370924382a072407274a93298a29794b692837092b9823290 box17151_8_gram1_run0_eq (box17151_8_gram1_run32_eq)

def box17151_8_gram1 : Tree 12 := .close 37 0xa874a86474834382846286427342843243104210321074a9219840a62184a06481939182403191a094604310a097a094928370924382a072407274a93298a29794b692837092b9823290
private theorem box17151_8_gram1_checked : box17151_8_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box17151_8_gram1_run (by decide +kernel)

private def box17151_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_8_gram0_right.bind (run row17151Orientation.signs 32 0xa031a130a310a387a0947384a86494537342a821842121304310321074a932844031431040a6a094403121404310a09740a6a07270a9a094a082a072a264a29494629452))).map Grid.toRows)
private def box17151_8_gram2_run0 : Option (Grid 12) := box17151_8_gram2_run0Rows.map Grid.ofRows
private theorem box17151_8_gram2_run0_eq : (box17151_8_gram0_right.bind (run row17151Orientation.signs 32 0xa031a130a310a387a0947384a86494537342a821842121304310321074a932844031431040a6a094403121404310a09740a6a07270a9a094a082a072a264a29494629452)) = box17151_8_gram2_run0 := by decide +kernel

private def box17151_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_8_gram2_run0.bind (run row17151Orientation.signs 2 0xa031a130))).map Grid.toRows)
private def box17151_8_gram2_run32 : Option (Grid 12) := box17151_8_gram2_run32Rows.map Grid.ofRows
private theorem box17151_8_gram2_run32_eq : (box17151_8_gram2_run0.bind (run row17151Orientation.signs 2 0xa031a130)) = box17151_8_gram2_run32 := by decide +kernel

private theorem box17151_8_gram2_run : box17151_8_gram0_right.bind (run row17151Orientation.signs 34 0xa031a130a310a387a0947384a86494537342a821842121304310321074a932844031431040a6a094403121404310a09740a6a07270a9a094a082a072a264a29494629452) = box17151_8_gram2_run32 :=
  run_from_eq row17151Orientation.signs 32 2 0xa031a130a310a387a0947384a86494537342a821842121304310321074a932844031431040a6a094403121404310a09740a6a07270a9a094a082a072a264a29494629452 box17151_8_gram2_run0_eq (box17151_8_gram2_run32_eq)

def box17151_8_gram2 : Tree 12 := .close 34 0xa031a130a310a387a0947384a86494537342a821842121304310321074a932844031431040a6a094403121404310a09740a6a07270a9a094a082a072a264a29494629452
private theorem box17151_8_gram2_checked : box17151_8_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box17151_8_gram2_run (by decide +kernel)

def box17151_8_gram0 : Tree 12 := .split 17 0x4021214074a6428676a484b2402174a6428676a484b274a6428670828462764282b6 2 9 (-119144605669814) box17151_8_gram1 box17151_8_gram2
private theorem box17151_8_gram0_checked : box17151_8_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_8_start = true :=
  Tree.checkToFrom_split_eq box17151_8_gram0_run box17151_8_gram0_left_eq box17151_8_gram0_right_eq box17151_8_gram1_checked box17151_8_gram2_checked

def box17151_8 : CoherenceTree 12 := .box box17151_8_gram0

theorem box17151_8_checked : box17151_8.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17151_8_gram0)
    box17151_8_start_eq box17151_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
