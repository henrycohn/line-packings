module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23069_6_start : Option (Grid 12) := box23069_6_startRows.map Grid.ofRows
private theorem box23069_6_start_eq : (some (angleStart row23069Pattern row23069Cuts (207482242207841, 207851678114774))) = box23069_6_start := by decide +kernel

private def box23069_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_start.bind (run row23069Orientation.signs 16 0x80515021a9602130321095b7b375a064b273a27382732153a062548132702130))).map Grid.toRows)
private def box23069_6_gram0_run0 : Option (Grid 12) := box23069_6_gram0_run0Rows.map Grid.ofRows
private theorem box23069_6_gram0_run0_eq : (box23069_6_start.bind (run row23069Orientation.signs 16 0x80515021a9602130321095b7b375a064b273a27382732153a062548132702130)) = box23069_6_gram0_run0 := by decide +kernel

private theorem box23069_6_gram0_run : box23069_6_start.bind (run row23069Orientation.signs 16 0x80515021a9602130321095b7b375a064b273a27382732153a062548132702130) = box23069_6_gram0_run0 :=
  box23069_6_gram0_run0_eq

private def box23069_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram0_run0 0 0 8 9 (115619683091268) false).map Grid.toRows)
private def box23069_6_gram0_left : Option (Grid 12) := box23069_6_gram0_leftRows.map Grid.ofRows
private theorem box23069_6_gram0_left_eq : splitChild? row23069Orientation.signs box23069_6_gram0_run0 0 0 8 9 (115619683091268) false = box23069_6_gram0_left := by decide +kernel

private def box23069_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram0_run0 0 0 8 9 (115619683091268) true).map Grid.toRows)
private def box23069_6_gram0_right : Option (Grid 12) := box23069_6_gram0_rightRows.map Grid.ofRows
private theorem box23069_6_gram0_right_eq : splitChild? row23069Orientation.signs box23069_6_gram0_run0 0 0 8 9 (115619683091268) true = box23069_6_gram0_right := by decide +kernel

private def box23069_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram0_left.bind (run row23069Orientation.signs 19 0x7032654021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23069_6_gram1_run0 : Option (Grid 12) := box23069_6_gram1_run0Rows.map Grid.ofRows
private theorem box23069_6_gram1_run0_eq : (box23069_6_gram0_left.bind (run row23069Orientation.signs 19 0x7032654021303210215321303210215321303210215321303210215321303210215321303210)) = box23069_6_gram1_run0 := by decide +kernel

private theorem box23069_6_gram1_run : box23069_6_gram0_left.bind (run row23069Orientation.signs 19 0x7032654021303210215321303210215321303210215321303210215321303210215321303210) = box23069_6_gram1_run0 :=
  box23069_6_gram1_run0_eq

private def box23069_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram1_run0 0 0 9 10 (97937807661434) false).map Grid.toRows)
private def box23069_6_gram1_left : Option (Grid 12) := box23069_6_gram1_leftRows.map Grid.ofRows
private theorem box23069_6_gram1_left_eq : splitChild? row23069Orientation.signs box23069_6_gram1_run0 0 0 9 10 (97937807661434) false = box23069_6_gram1_left := by decide +kernel

private def box23069_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram1_run0 0 0 9 10 (97937807661434) true).map Grid.toRows)
private def box23069_6_gram1_right : Option (Grid 12) := box23069_6_gram1_rightRows.map Grid.ofRows
private theorem box23069_6_gram1_right_eq : splitChild? row23069Orientation.signs box23069_6_gram1_run0 0 0 9 10 (97937807661434) true = box23069_6_gram1_right := by decide +kernel

private def box23069_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9))).map Grid.toRows)
private def box23069_6_gram2_run0 : Option (Grid 12) := box23069_6_gram2_run0Rows.map Grid.ofRows
private theorem box23069_6_gram2_run0_eq : (box23069_6_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9)) = box23069_6_gram2_run0 := by decide +kernel

private theorem box23069_6_gram2_run : box23069_6_gram1_left.bind (run row23069Orientation.signs 3 0x7120709474a9) = box23069_6_gram2_run0 :=
  box23069_6_gram2_run0_eq

private def box23069_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram2_run0 0 0 8 9 (72108931745805) false).map Grid.toRows)
private def box23069_6_gram2_left : Option (Grid 12) := box23069_6_gram2_leftRows.map Grid.ofRows
private theorem box23069_6_gram2_left_eq : splitChild? row23069Orientation.signs box23069_6_gram2_run0 0 0 8 9 (72108931745805) false = box23069_6_gram2_left := by decide +kernel

private def box23069_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram2_run0 0 0 8 9 (72108931745805) true).map Grid.toRows)
private def box23069_6_gram2_right : Option (Grid 12) := box23069_6_gram2_rightRows.map Grid.ofRows
private theorem box23069_6_gram2_right_eq : splitChild? row23069Orientation.signs box23069_6_gram2_run0 0 0 8 9 (72108931745805) true = box23069_6_gram2_right := by decide +kernel

private def box23069_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram2_left.bind (run row23069Orientation.signs 8 0x40977032409132719031719491849183))).map Grid.toRows)
private def box23069_6_gram3_run0 : Option (Grid 12) := box23069_6_gram3_run0Rows.map Grid.ofRows
private theorem box23069_6_gram3_run0_eq : (box23069_6_gram2_left.bind (run row23069Orientation.signs 8 0x40977032409132719031719491849183)) = box23069_6_gram3_run0 := by decide +kernel

private theorem box23069_6_gram3_run : box23069_6_gram2_left.bind (run row23069Orientation.signs 8 0x40977032409132719031719491849183) = box23069_6_gram3_run0 :=
  box23069_6_gram3_run0_eq

def box23069_6_gram3 : Tree 12 := .close 8 0x40977032409132719031719491849183
private theorem box23069_6_gram3_checked : box23069_6_gram3.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram3_run (by decide +kernel)

private theorem box23069_6_gram4_run : box23069_6_gram2_right.bind (run row23069Orientation.signs 0 0x0) = box23069_6_gram2_right :=
  run_from_zero row23069Orientation.signs 0 box23069_6_gram2_right

private def box23069_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram2_right 0 0 9 10 (61171763262842) false).map Grid.toRows)
private def box23069_6_gram4_left : Option (Grid 12) := box23069_6_gram4_leftRows.map Grid.ofRows
private theorem box23069_6_gram4_left_eq : splitChild? row23069Orientation.signs box23069_6_gram2_right 0 0 9 10 (61171763262842) false = box23069_6_gram4_left := by decide +kernel

private def box23069_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram2_right 0 0 9 10 (61171763262842) true).map Grid.toRows)
private def box23069_6_gram4_right : Option (Grid 12) := box23069_6_gram4_rightRows.map Grid.ofRows
private theorem box23069_6_gram4_right_eq : splitChild? row23069Orientation.signs box23069_6_gram2_right 0 0 9 10 (61171763262842) true = box23069_6_gram4_right := by decide +kernel

private def box23069_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram4_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_6_gram5_run0 : Option (Grid 12) := box23069_6_gram5_run0Rows.map Grid.ofRows
private theorem box23069_6_gram5_run0_eq : (box23069_6_gram4_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_6_gram5_run0 := by decide +kernel

private theorem box23069_6_gram5_run : box23069_6_gram4_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_6_gram5_run0 :=
  box23069_6_gram5_run0_eq

def box23069_6_gram5 : Tree 12 := .close 1 0xa794
private theorem box23069_6_gram5_checked : box23069_6_gram5.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram5_run (by decide +kernel)

private def box23069_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram4_right.bind (run row23069Orientation.signs 2 0xb0a8a094))).map Grid.toRows)
private def box23069_6_gram6_run0 : Option (Grid 12) := box23069_6_gram6_run0Rows.map Grid.ofRows
private theorem box23069_6_gram6_run0_eq : (box23069_6_gram4_right.bind (run row23069Orientation.signs 2 0xb0a8a094)) = box23069_6_gram6_run0 := by decide +kernel

private theorem box23069_6_gram6_run : box23069_6_gram4_right.bind (run row23069Orientation.signs 2 0xb0a8a094) = box23069_6_gram6_run0 :=
  box23069_6_gram6_run0_eq

private def box23069_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram6_run0 0 0 8 9 (93864307418536) false).map Grid.toRows)
private def box23069_6_gram6_left : Option (Grid 12) := box23069_6_gram6_leftRows.map Grid.ofRows
private theorem box23069_6_gram6_left_eq : splitChild? row23069Orientation.signs box23069_6_gram6_run0 0 0 8 9 (93864307418536) false = box23069_6_gram6_left := by decide +kernel

private def box23069_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram6_run0 0 0 8 9 (93864307418536) true).map Grid.toRows)
private def box23069_6_gram6_right : Option (Grid 12) := box23069_6_gram6_rightRows.map Grid.ofRows
private theorem box23069_6_gram6_right_eq : splitChild? row23069Orientation.signs box23069_6_gram6_run0 0 0 8 9 (93864307418536) true = box23069_6_gram6_right := by decide +kernel

private def box23069_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram6_left.bind (run row23069Orientation.signs 10 0x7321213032102173713232102173719491849183))).map Grid.toRows)
private def box23069_6_gram7_run0 : Option (Grid 12) := box23069_6_gram7_run0Rows.map Grid.ofRows
private theorem box23069_6_gram7_run0_eq : (box23069_6_gram6_left.bind (run row23069Orientation.signs 10 0x7321213032102173713232102173719491849183)) = box23069_6_gram7_run0 := by decide +kernel

private theorem box23069_6_gram7_run : box23069_6_gram6_left.bind (run row23069Orientation.signs 10 0x7321213032102173713232102173719491849183) = box23069_6_gram7_run0 :=
  box23069_6_gram7_run0_eq

def box23069_6_gram7 : Tree 12 := .close 10 0x7321213032102173713232102173719491849183
private theorem box23069_6_gram7_checked : box23069_6_gram7.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram7_run (by decide +kernel)

private def box23069_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram6_right.bind (run row23069Orientation.signs 2 0x95838690))).map Grid.toRows)
private def box23069_6_gram8_run0 : Option (Grid 12) := box23069_6_gram8_run0Rows.map Grid.ofRows
private theorem box23069_6_gram8_run0_eq : (box23069_6_gram6_right.bind (run row23069Orientation.signs 2 0x95838690)) = box23069_6_gram8_run0 := by decide +kernel

private theorem box23069_6_gram8_run : box23069_6_gram6_right.bind (run row23069Orientation.signs 2 0x95838690) = box23069_6_gram8_run0 :=
  box23069_6_gram8_run0_eq

private def box23069_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram8_run0 0 0 9 10 (79554785462138) false).map Grid.toRows)
private def box23069_6_gram8_left : Option (Grid 12) := box23069_6_gram8_leftRows.map Grid.ofRows
private theorem box23069_6_gram8_left_eq : splitChild? row23069Orientation.signs box23069_6_gram8_run0 0 0 9 10 (79554785462138) false = box23069_6_gram8_left := by decide +kernel

private def box23069_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram8_run0 0 0 9 10 (79554785462138) true).map Grid.toRows)
private def box23069_6_gram8_right : Option (Grid 12) := box23069_6_gram8_rightRows.map Grid.ofRows
private theorem box23069_6_gram8_right_eq : splitChild? row23069Orientation.signs box23069_6_gram8_run0 0 0 9 10 (79554785462138) true = box23069_6_gram8_right := by decide +kernel

private def box23069_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram8_left.bind (run row23069Orientation.signs 9 0x95b6659895b686936352659895b674a9b9a8))).map Grid.toRows)
private def box23069_6_gram9_run0 : Option (Grid 12) := box23069_6_gram9_run0Rows.map Grid.ofRows
private theorem box23069_6_gram9_run0_eq : (box23069_6_gram8_left.bind (run row23069Orientation.signs 9 0x95b6659895b686936352659895b674a9b9a8)) = box23069_6_gram9_run0 := by decide +kernel

private theorem box23069_6_gram9_run : box23069_6_gram8_left.bind (run row23069Orientation.signs 9 0x95b6659895b686936352659895b674a9b9a8) = box23069_6_gram9_run0 :=
  box23069_6_gram9_run0_eq

private def box23069_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram9_run0 0 0 8 9 (104741995254902) false).map Grid.toRows)
private def box23069_6_gram9_left : Option (Grid 12) := box23069_6_gram9_leftRows.map Grid.ofRows
private theorem box23069_6_gram9_left_eq : splitChild? row23069Orientation.signs box23069_6_gram9_run0 0 0 8 9 (104741995254902) false = box23069_6_gram9_left := by decide +kernel

private def box23069_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram9_run0 0 0 8 9 (104741995254902) true).map Grid.toRows)
private def box23069_6_gram9_right : Option (Grid 12) := box23069_6_gram9_rightRows.map Grid.ofRows
private theorem box23069_6_gram9_right_eq : splitChild? row23069Orientation.signs box23069_6_gram9_run0 0 0 8 9 (104741995254902) true = box23069_6_gram9_right := by decide +kernel

private def box23069_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram9_left.bind (run row23069Orientation.signs 23 0xb985859395835341b96043a9a3984398b098549795b6438580946584b96086b984a9b0a9a3b8b9a8b398b0988093))).map Grid.toRows)
private def box23069_6_gram10_run0 : Option (Grid 12) := box23069_6_gram10_run0Rows.map Grid.ofRows
private theorem box23069_6_gram10_run0_eq : (box23069_6_gram9_left.bind (run row23069Orientation.signs 23 0xb985859395835341b96043a9a3984398b098549795b6438580946584b96086b984a9b0a9a3b8b9a8b398b0988093)) = box23069_6_gram10_run0 := by decide +kernel

private theorem box23069_6_gram10_run : box23069_6_gram9_left.bind (run row23069Orientation.signs 23 0xb985859395835341b96043a9a3984398b098549795b6438580946584b96086b984a9b0a9a3b8b9a8b398b0988093) = box23069_6_gram10_run0 :=
  box23069_6_gram10_run0_eq

def box23069_6_gram10 : Tree 12 := .close 23 0xb985859395835341b96043a9a3984398b098549795b6438580946584b96086b984a9b0a9a3b8b9a8b398b0988093
private theorem box23069_6_gram10_checked : box23069_6_gram10.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram10_run (by decide +kernel)

private def box23069_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram9_right.bind (run row23069Orientation.signs 32 0x429792a6a2749274429792a4a274a27342312130321043a943a792a742878296879592538253215321303210a398539895b68693859321534231b960a3b8b3985398b09895b68273635287a9b0a9b9a8659887959583))).map Grid.toRows)
private def box23069_6_gram11_run0 : Option (Grid 12) := box23069_6_gram11_run0Rows.map Grid.ofRows
private theorem box23069_6_gram11_run0_eq : (box23069_6_gram9_right.bind (run row23069Orientation.signs 32 0x429792a6a2749274429792a4a274a27342312130321043a943a792a742878296879592538253215321303210a398539895b68693859321534231b960a3b8b3985398b09895b68273635287a9b0a9b9a8659887959583)) = box23069_6_gram11_run0 := by decide +kernel

private def box23069_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram11_run0.bind (run row23069Orientation.signs 11 0x429792a6a2749274429792a4a274a273423121303210))).map Grid.toRows)
private def box23069_6_gram11_run32 : Option (Grid 12) := box23069_6_gram11_run32Rows.map Grid.ofRows
private theorem box23069_6_gram11_run32_eq : (box23069_6_gram11_run0.bind (run row23069Orientation.signs 11 0x429792a6a2749274429792a4a274a273423121303210)) = box23069_6_gram11_run32 := by decide +kernel

private theorem box23069_6_gram11_run : box23069_6_gram9_right.bind (run row23069Orientation.signs 43 0x429792a6a2749274429792a4a274a27342312130321043a943a792a742878296879592538253215321303210a398539895b68693859321534231b960a3b8b3985398b09895b68273635287a9b0a9b9a8659887959583) = box23069_6_gram11_run32 :=
  run_from_eq row23069Orientation.signs 32 11 0x429792a6a2749274429792a4a274a27342312130321043a943a792a742878296879592538253215321303210a398539895b68693859321534231b960a3b8b3985398b09895b68273635287a9b0a9b9a8659887959583 box23069_6_gram11_run0_eq (box23069_6_gram11_run32_eq)

def box23069_6_gram11 : Tree 12 := .close 43 0x429792a6a2749274429792a4a274a27342312130321043a943a792a742878296879592538253215321303210a398539895b68693859321534231b960a3b8b3985398b09895b68273635287a9b0a9b9a8659887959583
private theorem box23069_6_gram11_checked : box23069_6_gram11.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram11_run (by decide +kernel)

def box23069_6_gram9 : Tree 12 := .split 9 0x95b6659895b686936352659895b674a9b9a8 8 9 (104741995254902) box23069_6_gram10 box23069_6_gram11
private theorem box23069_6_gram9_checked : box23069_6_gram9.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram9_run box23069_6_gram9_left_eq box23069_6_gram9_right_eq box23069_6_gram10_checked box23069_6_gram11_checked

private def box23069_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram8_right.bind (run row23069Orientation.signs 8 0x95627120709474a943a9b9a892a792a6))).map Grid.toRows)
private def box23069_6_gram12_run0 : Option (Grid 12) := box23069_6_gram12_run0Rows.map Grid.ofRows
private theorem box23069_6_gram12_run0_eq : (box23069_6_gram8_right.bind (run row23069Orientation.signs 8 0x95627120709474a943a9b9a892a792a6)) = box23069_6_gram12_run0 := by decide +kernel

private theorem box23069_6_gram12_run : box23069_6_gram8_right.bind (run row23069Orientation.signs 8 0x95627120709474a943a9b9a892a792a6) = box23069_6_gram12_run0 :=
  box23069_6_gram12_run0_eq

private def box23069_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram12_run0 0 0 8 9 (104741995254902) false).map Grid.toRows)
private def box23069_6_gram12_left : Option (Grid 12) := box23069_6_gram12_leftRows.map Grid.ofRows
private theorem box23069_6_gram12_left_eq : splitChild? row23069Orientation.signs box23069_6_gram12_run0 0 0 8 9 (104741995254902) false = box23069_6_gram12_left := by decide +kernel

private def box23069_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram12_run0 0 0 8 9 (104741995254902) true).map Grid.toRows)
private def box23069_6_gram12_right : Option (Grid 12) := box23069_6_gram12_rightRows.map Grid.ofRows
private theorem box23069_6_gram12_right_eq : splitChild? row23069Orientation.signs box23069_6_gram12_run0 0 0 8 9 (104741995254902) true = box23069_6_gram12_right := by decide +kernel

private def box23069_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram12_left.bind (run row23069Orientation.signs 31 0x82a1a281a27182312130321081baa1b8b1a8a297b175a19471949184819321737532713232712130321091a721737132213032102173a194719491849183))).map Grid.toRows)
private def box23069_6_gram13_run0 : Option (Grid 12) := box23069_6_gram13_run0Rows.map Grid.ofRows
private theorem box23069_6_gram13_run0_eq : (box23069_6_gram12_left.bind (run row23069Orientation.signs 31 0x82a1a281a27182312130321081baa1b8b1a8a297b175a19471949184819321737532713232712130321091a721737132213032102173a194719491849183)) = box23069_6_gram13_run0 := by decide +kernel

private theorem box23069_6_gram13_run : box23069_6_gram12_left.bind (run row23069Orientation.signs 31 0x82a1a281a27182312130321081baa1b8b1a8a297b175a19471949184819321737532713232712130321091a721737132213032102173a194719491849183) = box23069_6_gram13_run0 :=
  box23069_6_gram13_run0_eq

def box23069_6_gram13 : Tree 12 := .close 31 0x82a1a281a27182312130321081baa1b8b1a8a297b175a19471949184819321737532713232712130321091a721737132213032102173a194719491849183
private theorem box23069_6_gram13_checked : box23069_6_gram13.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram13_run (by decide +kernel)

private def box23069_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram12_right.bind (run row23069Orientation.signs 32 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a742a7a597a29792b68296a385a185a5b3a2b39283b253825395624281425182b9b398a59792b68296a385a5b3b253956286a9b9a8a5986598b398a398a5979583))).map Grid.toRows)
private def box23069_6_gram14_run0 : Option (Grid 12) := box23069_6_gram14_run0Rows.map Grid.ofRows
private theorem box23069_6_gram14_run0_eq : (box23069_6_gram12_right.bind (run row23069Orientation.signs 32 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a742a7a597a29792b68296a385a185a5b3a2b39283b253825395624281425182b9b398a59792b68296a385a5b3b253956286a9b9a8a5986598b398a398a5979583)) = box23069_6_gram14_run0 := by decide +kernel

private def box23069_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram14_run0.bind (run row23069Orientation.signs 26 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a7))).map Grid.toRows)
private def box23069_6_gram14_run32 : Option (Grid 12) := box23069_6_gram14_run32Rows.map Grid.ofRows
private theorem box23069_6_gram14_run32_eq : (box23069_6_gram14_run0.bind (run row23069Orientation.signs 26 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a7)) = box23069_6_gram14_run32 := by decide +kernel

private theorem box23069_6_gram14_run : box23069_6_gram12_right.bind (run row23069Orientation.signs 58 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a742a7a597a29792b68296a385a185a5b3a2b39283b253825395624281425182b9b398a59792b68296a385a5b3b253956286a9b9a8a5986598b398a398a5979583) = box23069_6_gram14_run32 :=
  run_from_eq row23069Orientation.signs 32 26 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a742a7a597a29792b68296a385a185a5b3a2b39283b253825395624281425182b9b398a59792b68296a385a5b3b253956286a9b9a8a5986598b398a398a5979583 box23069_6_gram14_run0_eq (box23069_6_gram14_run32_eq)

def box23069_6_gram14 : Tree 12 := .close 58 0xa185a1948593819391434352548143212130321085ba539895a7a597429792b691a42184a5b39583b253825385ba539895a792a742a7a597a29792b68296a385a185a5b3a2b39283b253825395624281425182b9b398a59792b68296a385a5b3b253956286a9b9a8a5986598b398a398a5979583
private theorem box23069_6_gram14_checked : box23069_6_gram14.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram14_run (by decide +kernel)

def box23069_6_gram12 : Tree 12 := .split 8 0x95627120709474a943a9b9a892a792a6 8 9 (104741995254902) box23069_6_gram13 box23069_6_gram14
private theorem box23069_6_gram12_checked : box23069_6_gram12.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram12_run box23069_6_gram12_left_eq box23069_6_gram12_right_eq box23069_6_gram13_checked box23069_6_gram14_checked

def box23069_6_gram8 : Tree 12 := .split 2 0x95838690 9 10 (79554785462138) box23069_6_gram9 box23069_6_gram12
private theorem box23069_6_gram8_checked : box23069_6_gram8.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram8_run box23069_6_gram8_left_eq box23069_6_gram8_right_eq box23069_6_gram9_checked box23069_6_gram12_checked

def box23069_6_gram6 : Tree 12 := .split 2 0xb0a8a094 8 9 (93864307418536) box23069_6_gram7 box23069_6_gram8
private theorem box23069_6_gram6_checked : box23069_6_gram6.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram6_run box23069_6_gram6_left_eq box23069_6_gram6_right_eq box23069_6_gram7_checked box23069_6_gram8_checked

def box23069_6_gram4 : Tree 12 := .split 0 0x0 9 10 (61171763262842) box23069_6_gram5 box23069_6_gram6
private theorem box23069_6_gram4_checked : box23069_6_gram4.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram4_run box23069_6_gram4_left_eq box23069_6_gram4_right_eq box23069_6_gram5_checked box23069_6_gram6_checked

def box23069_6_gram2 : Tree 12 := .split 3 0x7120709474a9 8 9 (72108931745805) box23069_6_gram3 box23069_6_gram4
private theorem box23069_6_gram2_checked : box23069_6_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram2_run box23069_6_gram2_left_eq box23069_6_gram2_right_eq box23069_6_gram3_checked box23069_6_gram4_checked

private def box23069_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram1_right.bind (run row23069Orientation.signs 32 0x52a995a792a7a29792b6a97595a4a5b3a2b3b9a3b2539562a532a320b3a9a3b8b3a892a7a385a094a573a532a320b3a9a3b8b3a890a7a29792a6a27370a2a072a960a320a29792a6a094))).map Grid.toRows)
private def box23069_6_gram15_run0 : Option (Grid 12) := box23069_6_gram15_run0Rows.map Grid.ofRows
private theorem box23069_6_gram15_run0_eq : (box23069_6_gram1_right.bind (run row23069Orientation.signs 32 0x52a995a792a7a29792b6a97595a4a5b3a2b3b9a3b2539562a532a320b3a9a3b8b3a892a7a385a094a573a532a320b3a9a3b8b3a890a7a29792a6a27370a2a072a960a320a29792a6a094)) = box23069_6_gram15_run0 := by decide +kernel

private def box23069_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram15_run0.bind (run row23069Orientation.signs 5 0x52a995a792a7a29792b6))).map Grid.toRows)
private def box23069_6_gram15_run32 : Option (Grid 12) := box23069_6_gram15_run32Rows.map Grid.ofRows
private theorem box23069_6_gram15_run32_eq : (box23069_6_gram15_run0.bind (run row23069Orientation.signs 5 0x52a995a792a7a29792b6)) = box23069_6_gram15_run32 := by decide +kernel

private theorem box23069_6_gram15_run : box23069_6_gram1_right.bind (run row23069Orientation.signs 37 0x52a995a792a7a29792b6a97595a4a5b3a2b3b9a3b2539562a532a320b3a9a3b8b3a892a7a385a094a573a532a320b3a9a3b8b3a890a7a29792a6a27370a2a072a960a320a29792a6a094) = box23069_6_gram15_run32 :=
  run_from_eq row23069Orientation.signs 32 5 0x52a995a792a7a29792b6a97595a4a5b3a2b3b9a3b2539562a532a320b3a9a3b8b3a892a7a385a094a573a532a320b3a9a3b8b3a890a7a29792a6a27370a2a072a960a320a29792a6a094 box23069_6_gram15_run0_eq (box23069_6_gram15_run32_eq)

def box23069_6_gram15 : Tree 12 := .close 37 0x52a995a792a7a29792b6a97595a4a5b3a2b3b9a3b2539562a532a320b3a9a3b8b3a892a7a385a094a573a532a320b3a9a3b8b3a890a7a29792a6a27370a2a072a960a320a29792a6a094
private theorem box23069_6_gram15_checked : box23069_6_gram15.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram15_run (by decide +kernel)

def box23069_6_gram1 : Tree 12 := .split 19 0x7032654021303210215321303210215321303210215321303210215321303210215321303210 9 10 (97937807661434) box23069_6_gram2 box23069_6_gram15
private theorem box23069_6_gram1_checked : box23069_6_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram1_run box23069_6_gram1_left_eq box23069_6_gram1_right_eq box23069_6_gram2_checked box23069_6_gram15_checked

private def box23069_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram0_right.bind (run row23069Orientation.signs 8 0x21533210215365402130321021539184))).map Grid.toRows)
private def box23069_6_gram16_run0 : Option (Grid 12) := box23069_6_gram16_run0Rows.map Grid.ofRows
private theorem box23069_6_gram16_run0_eq : (box23069_6_gram0_right.bind (run row23069Orientation.signs 8 0x21533210215365402130321021539184)) = box23069_6_gram16_run0 := by decide +kernel

private theorem box23069_6_gram16_run : box23069_6_gram0_right.bind (run row23069Orientation.signs 8 0x21533210215365402130321021539184) = box23069_6_gram16_run0 :=
  box23069_6_gram16_run0_eq

private def box23069_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram16_run0 0 0 9 10 (75477176692933) false).map Grid.toRows)
private def box23069_6_gram16_left : Option (Grid 12) := box23069_6_gram16_leftRows.map Grid.ofRows
private theorem box23069_6_gram16_left_eq : splitChild? row23069Orientation.signs box23069_6_gram16_run0 0 0 9 10 (75477176692933) false = box23069_6_gram16_left := by decide +kernel

private def box23069_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram16_run0 0 0 9 10 (75477176692933) true).map Grid.toRows)
private def box23069_6_gram16_right : Option (Grid 12) := box23069_6_gram16_rightRows.map Grid.ofRows
private theorem box23069_6_gram16_right_eq : splitChild? row23069Orientation.signs box23069_6_gram16_run0 0 0 9 10 (75477176692933) true = box23069_6_gram16_right := by decide +kernel

private def box23069_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram16_left.bind (run row23069Orientation.signs 13 0x987474a9a97474a9a97474a9a97474a9718587947194a97474a9))).map Grid.toRows)
private def box23069_6_gram17_run0 : Option (Grid 12) := box23069_6_gram17_run0Rows.map Grid.ofRows
private theorem box23069_6_gram17_run0_eq : (box23069_6_gram16_left.bind (run row23069Orientation.signs 13 0x987474a9a97474a9a97474a9a97474a9718587947194a97474a9)) = box23069_6_gram17_run0 := by decide +kernel

private theorem box23069_6_gram17_run : box23069_6_gram16_left.bind (run row23069Orientation.signs 13 0x987474a9a97474a9a97474a9a97474a9718587947194a97474a9) = box23069_6_gram17_run0 :=
  box23069_6_gram17_run0_eq

private def box23069_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram17_run0 0 0 8 9 (156446320557657) false).map Grid.toRows)
private def box23069_6_gram17_left : Option (Grid 12) := box23069_6_gram17_leftRows.map Grid.ofRows
private theorem box23069_6_gram17_left_eq : splitChild? row23069Orientation.signs box23069_6_gram17_run0 0 0 8 9 (156446320557657) false = box23069_6_gram17_left := by decide +kernel

private def box23069_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram17_run0 0 0 8 9 (156446320557657) true).map Grid.toRows)
private def box23069_6_gram17_right : Option (Grid 12) := box23069_6_gram17_rightRows.map Grid.ofRows
private theorem box23069_6_gram17_right_eq : splitChild? row23069Orientation.signs box23069_6_gram17_run0 0 0 8 9 (156446320557657) true = box23069_6_gram17_right := by decide +kernel

private def box23069_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram17_left.bind (run row23069Orientation.signs 28 0x217321303210217321303210217321303210217332102173213032102173321021303210213032102130321076a47194915374a9a9749583))).map Grid.toRows)
private def box23069_6_gram18_run0 : Option (Grid 12) := box23069_6_gram18_run0Rows.map Grid.ofRows
private theorem box23069_6_gram18_run0_eq : (box23069_6_gram17_left.bind (run row23069Orientation.signs 28 0x217321303210217321303210217321303210217332102173213032102173321021303210213032102130321076a47194915374a9a9749583)) = box23069_6_gram18_run0 := by decide +kernel

private theorem box23069_6_gram18_run : box23069_6_gram17_left.bind (run row23069Orientation.signs 28 0x217321303210217321303210217321303210217332102173213032102173321021303210213032102130321076a47194915374a9a9749583) = box23069_6_gram18_run0 :=
  box23069_6_gram18_run0_eq

private def box23069_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram18_run0 0 0 8 9 (136033001824462) false).map Grid.toRows)
private def box23069_6_gram18_left : Option (Grid 12) := box23069_6_gram18_leftRows.map Grid.ofRows
private theorem box23069_6_gram18_left_eq : splitChild? row23069Orientation.signs box23069_6_gram18_run0 0 0 8 9 (136033001824462) false = box23069_6_gram18_left := by decide +kernel

private def box23069_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram18_run0 0 0 8 9 (136033001824462) true).map Grid.toRows)
private def box23069_6_gram18_right : Option (Grid 12) := box23069_6_gram18_rightRows.map Grid.ofRows
private theorem box23069_6_gram18_right_eq : splitChild? row23069Orientation.signs box23069_6_gram18_run0 0 0 8 9 (136033001824462) true = box23069_6_gram18_right := by decide +kernel

private def box23069_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram18_left.bind (run row23069Orientation.signs 32 0x65988693217321303210217321303210217363522130321021732130321021733210217321303210217332102173213032102173213032102173321095b62173713221303210b9a8217321303210))).map Grid.toRows)
private def box23069_6_gram19_run0 : Option (Grid 12) := box23069_6_gram19_run0Rows.map Grid.ofRows
private theorem box23069_6_gram19_run0_eq : (box23069_6_gram18_left.bind (run row23069Orientation.signs 32 0x65988693217321303210217321303210217363522130321021732130321021733210217321303210217332102173213032102173213032102173321095b62173713221303210b9a8217321303210)) = box23069_6_gram19_run0 := by decide +kernel

private def box23069_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram19_run0.bind (run row23069Orientation.signs 7 0x6598869321732130321021732130))).map Grid.toRows)
private def box23069_6_gram19_run32 : Option (Grid 12) := box23069_6_gram19_run32Rows.map Grid.ofRows
private theorem box23069_6_gram19_run32_eq : (box23069_6_gram19_run0.bind (run row23069Orientation.signs 7 0x6598869321732130321021732130)) = box23069_6_gram19_run32 := by decide +kernel

private theorem box23069_6_gram19_run : box23069_6_gram18_left.bind (run row23069Orientation.signs 39 0x65988693217321303210217321303210217363522130321021732130321021733210217321303210217332102173213032102173213032102173321095b62173713221303210b9a8217321303210) = box23069_6_gram19_run32 :=
  run_from_eq row23069Orientation.signs 32 7 0x65988693217321303210217321303210217363522130321021732130321021733210217321303210217332102173213032102173213032102173321095b62173713221303210b9a8217321303210 box23069_6_gram19_run0_eq (box23069_6_gram19_run32_eq)

private def box23069_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram19_run32 0 0 9 10 (62177997407336) false).map Grid.toRows)
private def box23069_6_gram19_left : Option (Grid 12) := box23069_6_gram19_leftRows.map Grid.ofRows
private theorem box23069_6_gram19_left_eq : splitChild? row23069Orientation.signs box23069_6_gram19_run32 0 0 9 10 (62177997407336) false = box23069_6_gram19_left := by decide +kernel

private def box23069_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram19_run32 0 0 9 10 (62177997407336) true).map Grid.toRows)
private def box23069_6_gram19_right : Option (Grid 12) := box23069_6_gram19_rightRows.map Grid.ofRows
private theorem box23069_6_gram19_right_eq : splitChild? row23069Orientation.signs box23069_6_gram19_run32 0 0 9 10 (62177997407336) true = box23069_6_gram19_right := by decide +kernel

private def box23069_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram19_left.bind (run row23069Orientation.signs 1 0xa794))).map Grid.toRows)
private def box23069_6_gram20_run0 : Option (Grid 12) := box23069_6_gram20_run0Rows.map Grid.ofRows
private theorem box23069_6_gram20_run0_eq : (box23069_6_gram19_left.bind (run row23069Orientation.signs 1 0xa794)) = box23069_6_gram20_run0 := by decide +kernel

private theorem box23069_6_gram20_run : box23069_6_gram19_left.bind (run row23069Orientation.signs 1 0xa794) = box23069_6_gram20_run0 :=
  box23069_6_gram20_run0_eq

def box23069_6_gram20 : Tree 12 := .close 1 0xa794
private theorem box23069_6_gram20_checked : box23069_6_gram20.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram20_run (by decide +kernel)

private def box23069_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram19_right.bind (run row23069Orientation.signs 32 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b37592759584a5b3b9832173875375622130321073a9a3b8b39865975487b37571942173875375622130321087a976a974a9b9a8a598659892a786932173635221303210))).map Grid.toRows)
private def box23069_6_gram21_run0 : Option (Grid 12) := box23069_6_gram21_run0Rows.map Grid.ofRows
private theorem box23069_6_gram21_run0_eq : (box23069_6_gram19_right.bind (run row23069Orientation.signs 32 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b37592759584a5b3b9832173875375622130321073a9a3b8b39865975487b37571942173875375622130321087a976a974a9b9a8a598659892a786932173635221303210)) = box23069_6_gram21_run0 := by decide +kernel

private def box23069_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram21_run0.bind (run row23069Orientation.signs 25 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b3759275))).map Grid.toRows)
private def box23069_6_gram21_run32 : Option (Grid 12) := box23069_6_gram21_run32Rows.map Grid.ofRows
private theorem box23069_6_gram21_run32_eq : (box23069_6_gram21_run0.bind (run row23069Orientation.signs 25 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b3759275)) = box23069_6_gram21_run32 := by decide +kernel

private theorem box23069_6_gram21_run : box23069_6_gram19_right.bind (run row23069Orientation.signs 57 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b37592759584a5b3b9832173875375622130321073a9a3b8b39865975487b37571942173875375622130321087a976a974a9b9a8a598659892a786932173635221303210) = box23069_6_gram21_run32 :=
  run_from_eq row23069Orientation.signs 32 25 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b37592759584a5b3b9832173875375622130321073a9a3b8b39865975487b37571942173875375622130321087a976a974a9b9a8a598659892a786932173635221303210 box23069_6_gram21_run0_eq (box23069_6_gram21_run32_eq)

def box23069_6_gram21 : Tree 12 := .close 57 0x827482648693875382536352534142312130321085ba84bab4a973a943a9a3b8b39843a7a59754974297b48795b6b37592759584a5b3b9832173875375622130321073a9a3b8b39865975487b37571942173875375622130321087a976a974a9b9a8a598659892a786932173635221303210
private theorem box23069_6_gram21_checked : box23069_6_gram21.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram21_run (by decide +kernel)

def box23069_6_gram19 : Tree 12 := .split 39 0x65988693217321303210217321303210217363522130321021732130321021733210217321303210217332102173213032102173213032102173321095b62173713221303210b9a8217321303210 9 10 (62177997407336) box23069_6_gram20 box23069_6_gram21
private theorem box23069_6_gram19_checked : box23069_6_gram19.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram19_run box23069_6_gram19_left_eq box23069_6_gram19_right_eq box23069_6_gram20_checked box23069_6_gram21_checked

private def box23069_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram18_right.bind (run row23069Orientation.signs 14 0x87518741849571857194958481939153548154878794918481939583))).map Grid.toRows)
private def box23069_6_gram22_run0 : Option (Grid 12) := box23069_6_gram22_run0Rows.map Grid.ofRows
private theorem box23069_6_gram22_run0_eq : (box23069_6_gram18_right.bind (run row23069Orientation.signs 14 0x87518741849571857194958481939153548154878794918481939583)) = box23069_6_gram22_run0 := by decide +kernel

private theorem box23069_6_gram22_run : box23069_6_gram18_right.bind (run row23069Orientation.signs 14 0x87518741849571857194958481939153548154878794918481939583) = box23069_6_gram22_run0 :=
  box23069_6_gram22_run0_eq

def box23069_6_gram22 : Tree 12 := .close 14 0x87518741849571857194958481939153548154878794918481939583
private theorem box23069_6_gram22_checked : box23069_6_gram22.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram22_run (by decide +kernel)

def box23069_6_gram18 : Tree 12 := .split 28 0x217321303210217321303210217321303210217332102173213032102173321021303210213032102130321076a47194915374a9a9749583 8 9 (136033001824462) box23069_6_gram19 box23069_6_gram22
private theorem box23069_6_gram18_checked : box23069_6_gram18.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram18_run box23069_6_gram18_left_eq box23069_6_gram18_right_eq box23069_6_gram19_checked box23069_6_gram22_checked

private def box23069_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram17_right.bind (run row23069Orientation.signs 3 0x109591849583))).map Grid.toRows)
private def box23069_6_gram23_run0 : Option (Grid 12) := box23069_6_gram23_run0Rows.map Grid.ofRows
private theorem box23069_6_gram23_run0_eq : (box23069_6_gram17_right.bind (run row23069Orientation.signs 3 0x109591849583)) = box23069_6_gram23_run0 := by decide +kernel

private theorem box23069_6_gram23_run : box23069_6_gram17_right.bind (run row23069Orientation.signs 3 0x109591849583) = box23069_6_gram23_run0 :=
  box23069_6_gram23_run0_eq

def box23069_6_gram23 : Tree 12 := .close 3 0x109591849583
private theorem box23069_6_gram23_checked : box23069_6_gram23.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram23_run (by decide +kernel)

def box23069_6_gram17 : Tree 12 := .split 13 0x987474a9a97474a9a97474a9a97474a9718587947194a97474a9 8 9 (156446320557657) box23069_6_gram18 box23069_6_gram23
private theorem box23069_6_gram17_checked : box23069_6_gram17.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram17_run box23069_6_gram17_left_eq box23069_6_gram17_right_eq box23069_6_gram18_checked box23069_6_gram23_checked

private def box23069_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram16_right.bind (run row23069Orientation.signs 21 0x98baa9b8b9a898baa9b8b9a8a597958398baa9b8b9a898baa9b8b9a8956298baa9b8b9a892a792a698a4))).map Grid.toRows)
private def box23069_6_gram24_run0 : Option (Grid 12) := box23069_6_gram24_run0Rows.map Grid.ofRows
private theorem box23069_6_gram24_run0_eq : (box23069_6_gram16_right.bind (run row23069Orientation.signs 21 0x98baa9b8b9a898baa9b8b9a8a597958398baa9b8b9a898baa9b8b9a8956298baa9b8b9a892a792a698a4)) = box23069_6_gram24_run0 := by decide +kernel

private theorem box23069_6_gram24_run : box23069_6_gram16_right.bind (run row23069Orientation.signs 21 0x98baa9b8b9a898baa9b8b9a8a597958398baa9b8b9a898baa9b8b9a8956298baa9b8b9a892a792a698a4) = box23069_6_gram24_run0 :=
  box23069_6_gram24_run0_eq

private def box23069_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram24_run0 0 0 8 9 (152827131928517) false).map Grid.toRows)
private def box23069_6_gram24_left : Option (Grid 12) := box23069_6_gram24_leftRows.map Grid.ofRows
private theorem box23069_6_gram24_left_eq : splitChild? row23069Orientation.signs box23069_6_gram24_run0 0 0 8 9 (152827131928517) false = box23069_6_gram24_left := by decide +kernel

private def box23069_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram24_run0 0 0 8 9 (152827131928517) true).map Grid.toRows)
private def box23069_6_gram24_right : Option (Grid 12) := box23069_6_gram24_rightRows.map Grid.ofRows
private theorem box23069_6_gram24_right_eq : splitChild? row23069Orientation.signs box23069_6_gram24_run0 0 0 8 9 (152827131928517) true = box23069_6_gram24_right := by decide +kernel

private def box23069_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram24_left.bind (run row23069Orientation.signs 20 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597a3b8b9a895a8a598))).map Grid.toRows)
private def box23069_6_gram25_run0 : Option (Grid 12) := box23069_6_gram25_run0Rows.map Grid.ofRows
private theorem box23069_6_gram25_run0_eq : (box23069_6_gram24_left.bind (run row23069Orientation.signs 20 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597a3b8b9a895a8a598)) = box23069_6_gram25_run0 := by decide +kernel

private theorem box23069_6_gram25_run : box23069_6_gram24_left.bind (run row23069Orientation.signs 20 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597a3b8b9a895a8a598) = box23069_6_gram25_run0 :=
  box23069_6_gram25_run0_eq

private def box23069_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram25_run0 0 0 8 9 (134223407509892) false).map Grid.toRows)
private def box23069_6_gram25_left : Option (Grid 12) := box23069_6_gram25_leftRows.map Grid.ofRows
private theorem box23069_6_gram25_left_eq : splitChild? row23069Orientation.signs box23069_6_gram25_run0 0 0 8 9 (134223407509892) false = box23069_6_gram25_left := by decide +kernel

private def box23069_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_6_gram25_run0 0 0 8 9 (134223407509892) true).map Grid.toRows)
private def box23069_6_gram25_right : Option (Grid 12) := box23069_6_gram25_rightRows.map Grid.ofRows
private theorem box23069_6_gram25_right_eq : splitChild? row23069Orientation.signs box23069_6_gram25_run0 0 0 8 9 (134223407509892) true = box23069_6_gram25_right := by decide +kernel

private def box23069_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram25_left.bind (run row23069Orientation.signs 21 0xba8585ba85a9a59795a6a5b3958365b285ba95a8b398a597a385a5b3b253a9b8b9a895a8b398a597a385))).map Grid.toRows)
private def box23069_6_gram26_run0 : Option (Grid 12) := box23069_6_gram26_run0Rows.map Grid.ofRows
private theorem box23069_6_gram26_run0_eq : (box23069_6_gram25_left.bind (run row23069Orientation.signs 21 0xba8585ba85a9a59795a6a5b3958365b285ba95a8b398a597a385a5b3b253a9b8b9a895a8b398a597a385)) = box23069_6_gram26_run0 := by decide +kernel

private theorem box23069_6_gram26_run : box23069_6_gram25_left.bind (run row23069Orientation.signs 21 0xba8585ba85a9a59795a6a5b3958365b285ba95a8b398a597a385a5b3b253a9b8b9a895a8b398a597a385) = box23069_6_gram26_run0 :=
  box23069_6_gram26_run0_eq

def box23069_6_gram26 : Tree 12 := .close 21 0xba8585ba85a9a59795a6a5b3958365b285ba95a8b398a597a385a5b3b253a9b8b9a895a8b398a597a385
private theorem box23069_6_gram26_checked : box23069_6_gram26.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box23069_6_gram26_run (by decide +kernel)

private def box23069_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram25_right.bind (run row23069Orientation.signs 1 0xa098))).map Grid.toRows)
private def box23069_6_gram27_run0 : Option (Grid 12) := box23069_6_gram27_run0Rows.map Grid.ofRows
private theorem box23069_6_gram27_run0_eq : (box23069_6_gram25_right.bind (run row23069Orientation.signs 1 0xa098)) = box23069_6_gram27_run0 := by decide +kernel

private theorem box23069_6_gram27_run : box23069_6_gram25_right.bind (run row23069Orientation.signs 1 0xa098) = box23069_6_gram27_run0 :=
  box23069_6_gram27_run0_eq

def box23069_6_gram27 : Tree 12 := .close 1 0xa098
private theorem box23069_6_gram27_checked : box23069_6_gram27.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram27_run (by decide +kernel)

def box23069_6_gram25 : Tree 12 := .split 20 0x95a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a59795a8a597a3b8b9a895a8a598 8 9 (134223407509892) box23069_6_gram26 box23069_6_gram27
private theorem box23069_6_gram25_checked : box23069_6_gram25.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box23069_6_gram25_run box23069_6_gram25_left_eq box23069_6_gram25_right_eq box23069_6_gram26_checked box23069_6_gram27_checked

private def box23069_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_6_gram24_right.bind (run row23069Orientation.signs 7 0xa98598a48594a9849584a5939583))).map Grid.toRows)
private def box23069_6_gram28_run0 : Option (Grid 12) := box23069_6_gram28_run0Rows.map Grid.ofRows
private theorem box23069_6_gram28_run0_eq : (box23069_6_gram24_right.bind (run row23069Orientation.signs 7 0xa98598a48594a9849584a5939583)) = box23069_6_gram28_run0 := by decide +kernel

private theorem box23069_6_gram28_run : box23069_6_gram24_right.bind (run row23069Orientation.signs 7 0xa98598a48594a9849584a5939583) = box23069_6_gram28_run0 :=
  box23069_6_gram28_run0_eq

def box23069_6_gram28 : Tree 12 := .close 7 0xa98598a48594a9849584a5939583
private theorem box23069_6_gram28_checked : box23069_6_gram28.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box23069_6_gram28_run (by decide +kernel)

def box23069_6_gram24 : Tree 12 := .split 21 0x98baa9b8b9a898baa9b8b9a8a597958398baa9b8b9a898baa9b8b9a8956298baa9b8b9a892a792a698a4 8 9 (152827131928517) box23069_6_gram25 box23069_6_gram28
private theorem box23069_6_gram24_checked : box23069_6_gram24.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram24_run box23069_6_gram24_left_eq box23069_6_gram24_right_eq box23069_6_gram25_checked box23069_6_gram28_checked

def box23069_6_gram16 : Tree 12 := .split 8 0x21533210215365402130321021539184 9 10 (75477176692933) box23069_6_gram17 box23069_6_gram24
private theorem box23069_6_gram16_checked : box23069_6_gram16.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23069_6_gram16_run box23069_6_gram16_left_eq box23069_6_gram16_right_eq box23069_6_gram17_checked box23069_6_gram24_checked

def box23069_6_gram0 : Tree 12 := .split 16 0x80515021a9602130321095b7b375a064b273a27382732153a062548132702130 8 9 (115619683091268) box23069_6_gram1 box23069_6_gram16
private theorem box23069_6_gram0_checked : box23069_6_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_6_start = true :=
  Tree.checkToFrom_split_eq box23069_6_gram0_run box23069_6_gram0_left_eq box23069_6_gram0_right_eq box23069_6_gram1_checked box23069_6_gram16_checked

def box23069_6 : CoherenceTree 12 := .box box23069_6_gram0

theorem box23069_6_checked : box23069_6.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23069_6_gram0)
    box23069_6_start_eq box23069_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
