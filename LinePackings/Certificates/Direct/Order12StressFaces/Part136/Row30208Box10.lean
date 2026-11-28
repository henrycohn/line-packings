module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30208Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30208 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30208_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30208Pattern row30208Cuts (208221114021707, 209698857649439)))).map Grid.toRows)
private def box30208_10_start : Option (Grid 12) := box30208_10_startRows.map Grid.ofRows
private theorem box30208_10_start_eq : (some (angleStart row30208Pattern row30208Cuts (208221114021707, 209698857649439))) = box30208_10_start := by decide +kernel

private def box30208_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_10_start.bind (run row30208Orientation.signs 32 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21bab7a875a8a8b785b781b7ba87b087608772b5a1b571b5b2a571a57683b083b073807387ba75bab7a875a8b3a8a8b785b7a3b7b3a7ba87a387a1b5ba8587b3b391))).map Grid.toRows)
private def box30208_10_gram0_run0 : Option (Grid 12) := box30208_10_gram0_run0Rows.map Grid.ofRows
private theorem box30208_10_gram0_run0_eq : (box30208_10_start.bind (run row30208Orientation.signs 32 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21bab7a875a8a8b785b781b7ba87b087608772b5a1b571b5b2a571a57683b083b073807387ba75bab7a875a8b3a8a8b785b7a3b7b3a7ba87a387a1b5ba8587b3b391)) = box30208_10_gram0_run0 := by decide +kernel

private def box30208_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_10_gram0_run0.bind (run row30208Orientation.signs 32 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21ba))).map Grid.toRows)
private def box30208_10_gram0_run32 : Option (Grid 12) := box30208_10_gram0_run32Rows.map Grid.ofRows
private theorem box30208_10_gram0_run32_eq : (box30208_10_gram0_run0.bind (run row30208Orientation.signs 32 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21ba)) = box30208_10_gram0_run32 := by decide +kernel

private def box30208_10_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30208_10_gram0_run32.bind (run row30208Orientation.signs 13 0x7051502121707120751075ba71bab7a8a1b721b750b7ba877286))).map Grid.toRows)
private def box30208_10_gram0_run64 : Option (Grid 12) := box30208_10_gram0_run64Rows.map Grid.ofRows
private theorem box30208_10_gram0_run64_eq : (box30208_10_gram0_run32.bind (run row30208Orientation.signs 13 0x7051502121707120751075ba71bab7a8a1b721b750b7ba877286)) = box30208_10_gram0_run64 := by decide +kernel

private theorem box30208_10_gram0_run : box30208_10_start.bind (run row30208Orientation.signs 77 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21bab7a875a8a8b785b781b7ba87b087608772b5a1b571b5b2a571a57683b083b073807387ba75bab7a875a8b3a8a8b785b7a3b7b3a7ba87a387a1b5ba8587b3b391) = box30208_10_gram0_run64 :=
  run_from_eq row30208Orientation.signs 32 45 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21bab7a875a8a8b785b781b7ba87b087608772b5a1b571b5b2a571a57683b083b073807387ba75bab7a875a8b3a8a8b785b7a3b7b3a7ba87a387a1b5ba8587b3b391 box30208_10_gram0_run0_eq (run_from_eq row30208Orientation.signs 32 13 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21ba box30208_10_gram0_run32_eq (box30208_10_gram0_run64_eq))

def box30208_10_gram0 : Tree 12 := .close 77 0x7051502121707120751075ba71bab7a8a1b721b750b7ba87728682a5726350a2a062b07171b03270721087ba82ba72ba71ba75a872a8a8b785b7a1b7a0b7ba87a6877683a083a673b071725171b0821087ba75ba81ba71ba21bab7a875a8a8b785b781b7ba87b087608772b5a1b571b5b2a571a57683b083b073807387ba75bab7a875a8b3a8a8b785b7a3b7b3a7ba87a387a1b5ba8587b3b391
private theorem box30208_10_gram0_checked : box30208_10_gram0.checkToFrom row30208Orientation.signs (fun _ => false) box30208_10_start = true :=
  Tree.checkToFrom_close_eq box30208_10_gram0_run (by decide +kernel)

def box30208_10 : CoherenceTree 12 := .box box30208_10_gram0

theorem box30208_10_checked : box30208_10.withAngles row30208Pattern row30208Orientation.signs row30208Cuts
    (fun _ _ => false) (208221114021707, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30208Pattern) (s := row30208Orientation.signs) (cuts := row30208Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 209698857649439)) (t := box30208_10_gram0)
    box30208_10_start_eq box30208_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
