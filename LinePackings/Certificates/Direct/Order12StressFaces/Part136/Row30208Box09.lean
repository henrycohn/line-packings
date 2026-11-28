module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box30208_9_start : Option (Grid 12) := box30208_9_startRows.map Grid.ofRows
private theorem box30208_9_start_eq : (some (angleStart row30208Pattern row30208Cuts (207482242207841, 208221114021707))) = box30208_9_start := by decide +kernel

private def box30208_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_9_start.bind (run row30208Orientation.signs 32 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba71ba21bab7a8ba87a68782b572b5a1b571b5b2a582a571a57683a083a673b073807387ba85ba75baa8b785b7a3b7ba87a387a1b5768387bab7a875a8ba8787b3))).map Grid.toRows)
private def box30208_9_gram0_run0 : Option (Grid 12) := box30208_9_gram0_run0Rows.map Grid.ofRows
private theorem box30208_9_gram0_run0_eq : (box30208_9_start.bind (run row30208Orientation.signs 32 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba71ba21bab7a8ba87a68782b572b5a1b571b5b2a582a571a57683a083a673b073807387ba85ba75baa8b785b7a3b7ba87a387a1b5768387bab7a875a8ba8787b3)) = box30208_9_gram0_run0 := by decide +kernel

private def box30208_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_9_gram0_run0.bind (run row30208Orientation.signs 18 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba))).map Grid.toRows)
private def box30208_9_gram0_run32 : Option (Grid 12) := box30208_9_gram0_run32Rows.map Grid.ofRows
private theorem box30208_9_gram0_run32_eq : (box30208_9_gram0_run0.bind (run row30208Orientation.signs 18 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba)) = box30208_9_gram0_run32 := by decide +kernel

private theorem box30208_9_gram0_run : box30208_9_start.bind (run row30208Orientation.signs 50 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba71ba21bab7a8ba87a68782b572b5a1b571b5b2a582a571a57683a083a673b073807387ba85ba75baa8b785b7a3b7ba87a387a1b5768387bab7a875a8ba8787b3) = box30208_9_gram0_run32 :=
  run_from_eq row30208Orientation.signs 32 18 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba71ba21bab7a8ba87a68782b572b5a1b571b5b2a582a571a57683a083a673b073807387ba85ba75baa8b785b7a3b7ba87a387a1b5768387bab7a875a8ba8787b3 box30208_9_gram0_run0_eq (box30208_9_gram0_run32_eq)

def box30208_9_gram0 : Tree 12 := .close 50 0xa051502121707120726350a2a0623270721072a8a0b7b087608782a6b0a2b07187ba82ba71ba21bab7a8ba87a68782b572b5a1b571b5b2a582a571a57683a083a673b073807387ba85ba75baa8b785b7a3b7ba87a387a1b5768387bab7a875a8ba8787b3
private theorem box30208_9_gram0_checked : box30208_9_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_9_start = true :=
  Tree.checkToFrom_close_eq box30208_9_gram0_run (by decide +kernel)

def box30208_9 : CoherenceTree 12 := .box box30208_9_gram0

theorem box30208_9_checked : box30208_9.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box30208_9_gram0)
    box30208_9_start_eq box30208_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
