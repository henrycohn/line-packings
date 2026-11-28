module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18838_11_start : Option (Grid 12) := box18838_11_startRows.map Grid.ofRows
private theorem box18838_11_start_eq : (some (angleStart row18838Pattern row18838Cuts (207851678114774, 208221114021707))) = box18838_11_start := by decide +kernel

private def box18838_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130a386))).map Grid.toRows)
private def box18838_11_gram0_run0 : Option (Grid 12) := box18838_11_gram0_run0Rows.map Grid.ofRows
private theorem box18838_11_gram0_run0_eq : (box18838_11_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130a386)) = box18838_11_gram0_run0 := by decide +kernel

private theorem box18838_11_gram0_run : box18838_11_start.bind (run row18838Orientation.signs 21 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130a386) = box18838_11_gram0_run0 :=
  box18838_11_gram0_run0_eq

private def box18838_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram0_run0 0 0 8 9 (113624103092562) false).map Grid.toRows)
private def box18838_11_gram0_left : Option (Grid 12) := box18838_11_gram0_leftRows.map Grid.ofRows
private theorem box18838_11_gram0_left_eq : splitChild? row18838Orientation.signs box18838_11_gram0_run0 0 0 8 9 (113624103092562) false = box18838_11_gram0_left := by decide +kernel

private def box18838_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram0_run0 0 0 8 9 (113624103092562) true).map Grid.toRows)
private def box18838_11_gram0_right : Option (Grid 12) := box18838_11_gram0_rightRows.map Grid.ofRows
private theorem box18838_11_gram0_right_eq : splitChild? row18838Orientation.signs box18838_11_gram0_run0 0 0 8 9 (113624103092562) true = box18838_11_gram0_right := by decide +kernel

private def box18838_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram0_left.bind (run row18838Orientation.signs 23 0x6532502121303210a365a26521536532603221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18838_11_gram1_run0 : Option (Grid 12) := box18838_11_gram1_run0Rows.map Grid.ofRows
private theorem box18838_11_gram1_run0_eq : (box18838_11_gram0_left.bind (run row18838Orientation.signs 23 0x6532502121303210a365a26521536532603221303210215321303210215321303210215321303210215321303210)) = box18838_11_gram1_run0 := by decide +kernel

private theorem box18838_11_gram1_run : box18838_11_gram0_left.bind (run row18838Orientation.signs 23 0x6532502121303210a365a26521536532603221303210215321303210215321303210215321303210215321303210) = box18838_11_gram1_run0 :=
  box18838_11_gram1_run0_eq

private def box18838_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram1_run0 0 0 7 8 (115688162351394) false).map Grid.toRows)
private def box18838_11_gram1_left : Option (Grid 12) := box18838_11_gram1_leftRows.map Grid.ofRows
private theorem box18838_11_gram1_left_eq : splitChild? row18838Orientation.signs box18838_11_gram1_run0 0 0 7 8 (115688162351394) false = box18838_11_gram1_left := by decide +kernel

private def box18838_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram1_run0 0 0 7 8 (115688162351394) true).map Grid.toRows)
private def box18838_11_gram1_right : Option (Grid 12) := box18838_11_gram1_rightRows.map Grid.ofRows
private theorem box18838_11_gram1_right_eq : splitChild? row18838Orientation.signs box18838_11_gram1_run0 0 0 7 8 (115688162351394) true = box18838_11_gram1_right := by decide +kernel

private def box18838_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram1_left.bind (run row18838Orientation.signs 1 0x7083))).map Grid.toRows)
private def box18838_11_gram2_run0 : Option (Grid 12) := box18838_11_gram2_run0Rows.map Grid.ofRows
private theorem box18838_11_gram2_run0_eq : (box18838_11_gram1_left.bind (run row18838Orientation.signs 1 0x7083)) = box18838_11_gram2_run0 := by decide +kernel

private theorem box18838_11_gram2_run : box18838_11_gram1_left.bind (run row18838Orientation.signs 1 0x7083) = box18838_11_gram2_run0 :=
  box18838_11_gram2_run0_eq

private def box18838_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram2_run0 0 0 8 9 (69560036748830) false).map Grid.toRows)
private def box18838_11_gram2_left : Option (Grid 12) := box18838_11_gram2_leftRows.map Grid.ofRows
private theorem box18838_11_gram2_left_eq : splitChild? row18838Orientation.signs box18838_11_gram2_run0 0 0 8 9 (69560036748830) false = box18838_11_gram2_left := by decide +kernel

private def box18838_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram2_run0 0 0 8 9 (69560036748830) true).map Grid.toRows)
private def box18838_11_gram2_right : Option (Grid 12) := box18838_11_gram2_rightRows.map Grid.ofRows
private theorem box18838_11_gram2_right_eq : splitChild? row18838Orientation.signs box18838_11_gram2_run0 0 0 8 9 (69560036748830) true = box18838_11_gram2_right := by decide +kernel

private def box18838_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram2_left.bind (run row18838Orientation.signs 4 0x9864649898646498))).map Grid.toRows)
private def box18838_11_gram3_run0 : Option (Grid 12) := box18838_11_gram3_run0Rows.map Grid.ofRows
private theorem box18838_11_gram3_run0_eq : (box18838_11_gram2_left.bind (run row18838Orientation.signs 4 0x9864649898646498)) = box18838_11_gram3_run0 := by decide +kernel

private theorem box18838_11_gram3_run : box18838_11_gram2_left.bind (run row18838Orientation.signs 4 0x9864649898646498) = box18838_11_gram3_run0 :=
  box18838_11_gram3_run0_eq

def box18838_11_gram3 : Tree 12 := .close 4 0x9864649898646498
private theorem box18838_11_gram3_checked : box18838_11_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram3_run (by decide +kernel)

private def box18838_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram2_right.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_11_gram4_run0 : Option (Grid 12) := box18838_11_gram4_run0Rows.map Grid.ofRows
private theorem box18838_11_gram4_run0_eq : (box18838_11_gram2_right.bind (run row18838Orientation.signs 1 0x6498)) = box18838_11_gram4_run0 := by decide +kernel

private theorem box18838_11_gram4_run : box18838_11_gram2_right.bind (run row18838Orientation.signs 1 0x6498) = box18838_11_gram4_run0 :=
  box18838_11_gram4_run0_eq

private def box18838_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram4_run0 0 0 7 8 (72656125637078) false).map Grid.toRows)
private def box18838_11_gram4_left : Option (Grid 12) := box18838_11_gram4_leftRows.map Grid.ofRows
private theorem box18838_11_gram4_left_eq : splitChild? row18838Orientation.signs box18838_11_gram4_run0 0 0 7 8 (72656125637078) false = box18838_11_gram4_left := by decide +kernel

private def box18838_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram4_run0 0 0 7 8 (72656125637078) true).map Grid.toRows)
private def box18838_11_gram4_right : Option (Grid 12) := box18838_11_gram4_rightRows.map Grid.ofRows
private theorem box18838_11_gram4_right_eq : splitChild? row18838Orientation.signs box18838_11_gram4_run0 0 0 7 8 (72656125637078) true = box18838_11_gram4_right := by decide +kernel

private def box18838_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram4_left.bind (run row18838Orientation.signs 13 0x9086908460844081987190518031819791879184718481748173))).map Grid.toRows)
private def box18838_11_gram5_run0 : Option (Grid 12) := box18838_11_gram5_run0Rows.map Grid.ofRows
private theorem box18838_11_gram5_run0_eq : (box18838_11_gram4_left.bind (run row18838Orientation.signs 13 0x9086908460844081987190518031819791879184718481748173)) = box18838_11_gram5_run0 := by decide +kernel

private theorem box18838_11_gram5_run : box18838_11_gram4_left.bind (run row18838Orientation.signs 13 0x9086908460844081987190518031819791879184718481748173) = box18838_11_gram5_run0 :=
  box18838_11_gram5_run0_eq

def box18838_11_gram5 : Tree 12 := .close 13 0x9086908460844081987190518031819791879184718481748173
private theorem box18838_11_gram5_checked : box18838_11_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram5_run (by decide +kernel)

private def box18838_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram4_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_11_gram6_run0 : Option (Grid 12) := box18838_11_gram6_run0Rows.map Grid.ofRows
private theorem box18838_11_gram6_run0_eq : (box18838_11_gram4_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_11_gram6_run0 := by decide +kernel

private theorem box18838_11_gram6_run : box18838_11_gram4_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_11_gram6_run0 :=
  box18838_11_gram6_run0_eq

private def box18838_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram6_run0 0 0 8 9 (91592069920696) false).map Grid.toRows)
private def box18838_11_gram6_left : Option (Grid 12) := box18838_11_gram6_leftRows.map Grid.ofRows
private theorem box18838_11_gram6_left_eq : splitChild? row18838Orientation.signs box18838_11_gram6_run0 0 0 8 9 (91592069920696) false = box18838_11_gram6_left := by decide +kernel

private def box18838_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram6_run0 0 0 8 9 (91592069920696) true).map Grid.toRows)
private def box18838_11_gram6_right : Option (Grid 12) := box18838_11_gram6_rightRows.map Grid.ofRows
private theorem box18838_11_gram6_right_eq : splitChild? row18838Orientation.signs box18838_11_gram6_run0 0 0 8 9 (91592069920696) true = box18838_11_gram6_right := by decide +kernel

private def box18838_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram6_left.bind (run row18838Orientation.signs 2 0x61206084))).map Grid.toRows)
private def box18838_11_gram7_run0 : Option (Grid 12) := box18838_11_gram7_run0Rows.map Grid.ofRows
private theorem box18838_11_gram7_run0_eq : (box18838_11_gram6_left.bind (run row18838Orientation.signs 2 0x61206084)) = box18838_11_gram7_run0 := by decide +kernel

private theorem box18838_11_gram7_run : box18838_11_gram6_left.bind (run row18838Orientation.signs 2 0x61206084) = box18838_11_gram7_run0 :=
  box18838_11_gram7_run0_eq

private def box18838_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram7_run0 0 0 7 8 (94172143994236) false).map Grid.toRows)
private def box18838_11_gram7_left : Option (Grid 12) := box18838_11_gram7_leftRows.map Grid.ofRows
private theorem box18838_11_gram7_left_eq : splitChild? row18838Orientation.signs box18838_11_gram7_run0 0 0 7 8 (94172143994236) false = box18838_11_gram7_left := by decide +kernel

private def box18838_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram7_run0 0 0 7 8 (94172143994236) true).map Grid.toRows)
private def box18838_11_gram7_right : Option (Grid 12) := box18838_11_gram7_rightRows.map Grid.ofRows
private theorem box18838_11_gram7_right_eq : splitChild? row18838Orientation.signs box18838_11_gram7_run0 0 0 7 8 (94172143994236) true = box18838_11_gram7_right := by decide +kernel

private def box18838_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram7_left.bind (run row18838Orientation.signs 14 0x63212130321021636132213032106184817421637498618481748173))).map Grid.toRows)
private def box18838_11_gram8_run0 : Option (Grid 12) := box18838_11_gram8_run0Rows.map Grid.ofRows
private theorem box18838_11_gram8_run0_eq : (box18838_11_gram7_left.bind (run row18838Orientation.signs 14 0x63212130321021636132213032106184817421637498618481748173)) = box18838_11_gram8_run0 := by decide +kernel

private theorem box18838_11_gram8_run : box18838_11_gram7_left.bind (run row18838Orientation.signs 14 0x63212130321021636132213032106184817421637498618481748173) = box18838_11_gram8_run0 :=
  box18838_11_gram8_run0_eq

def box18838_11_gram8 : Tree 12 := .close 14 0x63212130321021636132213032106184817421637498618481748173
private theorem box18838_11_gram8_checked : box18838_11_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram8_run (by decide +kernel)

private def box18838_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram7_right.bind (run row18838Orientation.signs 4 0xa053a798a3b7b387))).map Grid.toRows)
private def box18838_11_gram9_run0 : Option (Grid 12) := box18838_11_gram9_run0Rows.map Grid.ofRows
private theorem box18838_11_gram9_run0_eq : (box18838_11_gram7_right.bind (run row18838Orientation.signs 4 0xa053a798a3b7b387)) = box18838_11_gram9_run0 := by decide +kernel

private theorem box18838_11_gram9_run : box18838_11_gram7_right.bind (run row18838Orientation.signs 4 0xa053a798a3b7b387) = box18838_11_gram9_run0 :=
  box18838_11_gram9_run0_eq

private def box18838_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram9_run0 0 0 8 9 (80576053334763) false).map Grid.toRows)
private def box18838_11_gram9_left : Option (Grid 12) := box18838_11_gram9_leftRows.map Grid.ofRows
private theorem box18838_11_gram9_left_eq : splitChild? row18838Orientation.signs box18838_11_gram9_run0 0 0 8 9 (80576053334763) false = box18838_11_gram9_left := by decide +kernel

private def box18838_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram9_run0 0 0 8 9 (80576053334763) true).map Grid.toRows)
private def box18838_11_gram9_right : Option (Grid 12) := box18838_11_gram9_rightRows.map Grid.ofRows
private theorem box18838_11_gram9_right_eq : splitChild? row18838Orientation.signs box18838_11_gram9_run0 0 0 8 9 (80576053334763) true = box18838_11_gram9_right := by decide +kernel

private def box18838_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram9_left.bind (run row18838Orientation.signs 2 0x60846498))).map Grid.toRows)
private def box18838_11_gram10_run0 : Option (Grid 12) := box18838_11_gram10_run0Rows.map Grid.ofRows
private theorem box18838_11_gram10_run0_eq : (box18838_11_gram9_left.bind (run row18838Orientation.signs 2 0x60846498)) = box18838_11_gram10_run0 := by decide +kernel

private theorem box18838_11_gram10_run : box18838_11_gram9_left.bind (run row18838Orientation.signs 2 0x60846498) = box18838_11_gram10_run0 :=
  box18838_11_gram10_run0_eq

private def box18838_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram10_run0 0 0 7 8 (104930153172815) false).map Grid.toRows)
private def box18838_11_gram10_left : Option (Grid 12) := box18838_11_gram10_leftRows.map Grid.ofRows
private theorem box18838_11_gram10_left_eq : splitChild? row18838Orientation.signs box18838_11_gram10_run0 0 0 7 8 (104930153172815) false = box18838_11_gram10_left := by decide +kernel

private def box18838_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram10_run0 0 0 7 8 (104930153172815) true).map Grid.toRows)
private def box18838_11_gram10_right : Option (Grid 12) := box18838_11_gram10_rightRows.map Grid.ofRows
private theorem box18838_11_gram10_right_eq : splitChild? row18838Orientation.signs box18838_11_gram10_run0 0 0 7 8 (104930153172815) true = box18838_11_gram10_right := by decide +kernel

private def box18838_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram10_left.bind (run row18838Orientation.signs 17 0x10323261632121306120321021a6a16561848174a163a2537498a3b7b38761848173))).map Grid.toRows)
private def box18838_11_gram11_run0 : Option (Grid 12) := box18838_11_gram11_run0Rows.map Grid.ofRows
private theorem box18838_11_gram11_run0_eq : (box18838_11_gram10_left.bind (run row18838Orientation.signs 17 0x10323261632121306120321021a6a16561848174a163a2537498a3b7b38761848173)) = box18838_11_gram11_run0 := by decide +kernel

private theorem box18838_11_gram11_run : box18838_11_gram10_left.bind (run row18838Orientation.signs 17 0x10323261632121306120321021a6a16561848174a163a2537498a3b7b38761848173) = box18838_11_gram11_run0 :=
  box18838_11_gram11_run0_eq

def box18838_11_gram11 : Tree 12 := .close 17 0x10323261632121306120321021a6a16561848174a163a2537498a3b7b38761848173
private theorem box18838_11_gram11_checked : box18838_11_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram11_run (by decide +kernel)

private def box18838_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram10_right.bind (run row18838Orientation.signs 32 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a2535062653250212150531072a843b6829642969286a36565a392a382a3a253a06250624231b6a893a8a498a8b7a3b7a0874286a36565a37263a253a7987698a8b7a3b743b7b387))).map Grid.toRows)
private def box18838_11_gram12_run0 : Option (Grid 12) := box18838_11_gram12_run0Rows.map Grid.ofRows
private theorem box18838_11_gram12_run0_eq : (box18838_11_gram10_right.bind (run row18838Orientation.signs 32 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a2535062653250212150531072a843b6829642969286a36565a392a382a3a253a06250624231b6a893a8a498a8b7a3b7a0874286a36565a37263a253a7987698a8b7a3b743b7b387)) = box18838_11_gram12_run0 := by decide +kernel

private def box18838_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram12_run0.bind (run row18838Orientation.signs 23 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a253506265325021))).map Grid.toRows)
private def box18838_11_gram12_run32 : Option (Grid 12) := box18838_11_gram12_run32Rows.map Grid.ofRows
private theorem box18838_11_gram12_run32_eq : (box18838_11_gram12_run0.bind (run row18838Orientation.signs 23 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a253506265325021)) = box18838_11_gram12_run32 := by decide +kernel

private theorem box18838_11_gram12_run : box18838_11_gram10_right.bind (run row18838Orientation.signs 55 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a2535062653250212150531072a843b6829642969286a36565a392a382a3a253a06250624231b6a893a8a498a8b7a3b7a0874286a36565a37263a253a7987698a8b7a3b743b7b387) = box18838_11_gram12_run32 :=
  run_from_eq row18838Orientation.signs 32 23 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a2535062653250212150531072a843b6829642969286a36565a392a382a3a253a06250624231b6a893a8a498a8b7a3b7a0874286a36565a37263a253a7987698a8b7a3b743b7b387 box18838_11_gram12_run0_eq (box18838_11_gram12_run32_eq)

def box18838_11_gram12 : Tree 12 := .close 55 0x6084806480a3a0636052a342a04240314321502121502130321032a64286217465a382a3a653a2535062653250212150531072a843b6829642969286a36565a392a382a3a253a06250624231b6a893a8a498a8b7a3b7a0874286a36565a37263a253a7987698a8b7a3b743b7b387
private theorem box18838_11_gram12_checked : box18838_11_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram12_run (by decide +kernel)

def box18838_11_gram10 : Tree 12 := .split 2 0x60846498 7 8 (104930153172815) box18838_11_gram11 box18838_11_gram12
private theorem box18838_11_gram10_checked : box18838_11_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram10_run box18838_11_gram10_left_eq box18838_11_gram10_right_eq box18838_11_gram11_checked box18838_11_gram12_checked

private def box18838_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram9_right.bind (run row18838Orientation.signs 3 0xa79864984398))).map Grid.toRows)
private def box18838_11_gram13_run0 : Option (Grid 12) := box18838_11_gram13_run0Rows.map Grid.ofRows
private theorem box18838_11_gram13_run0_eq : (box18838_11_gram9_right.bind (run row18838Orientation.signs 3 0xa79864984398)) = box18838_11_gram13_run0 := by decide +kernel

private theorem box18838_11_gram13_run : box18838_11_gram9_right.bind (run row18838Orientation.signs 3 0xa79864984398) = box18838_11_gram13_run0 :=
  box18838_11_gram13_run0_eq

private def box18838_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram13_run0 0 0 7 8 (104930153172815) false).map Grid.toRows)
private def box18838_11_gram13_left : Option (Grid 12) := box18838_11_gram13_leftRows.map Grid.ofRows
private theorem box18838_11_gram13_left_eq : splitChild? row18838Orientation.signs box18838_11_gram13_run0 0 0 7 8 (104930153172815) false = box18838_11_gram13_left := by decide +kernel

private def box18838_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram13_run0 0 0 7 8 (104930153172815) true).map Grid.toRows)
private def box18838_11_gram13_right : Option (Grid 12) := box18838_11_gram13_rightRows.map Grid.ofRows
private theorem box18838_11_gram13_right_eq : splitChild? row18838Orientation.signs box18838_11_gram13_run0 0 0 7 8 (104930153172815) true = box18838_11_gram13_right := by decide +kernel

private def box18838_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram13_left.bind (run row18838Orientation.signs 26 0x32a99286a36582949384a2536532423143212130321043874296928692a382a32163a25393a8a8b7a3b743b7b387618481748173))).map Grid.toRows)
private def box18838_11_gram14_run0 : Option (Grid 12) := box18838_11_gram14_run0Rows.map Grid.ofRows
private theorem box18838_11_gram14_run0_eq : (box18838_11_gram13_left.bind (run row18838Orientation.signs 26 0x32a99286a36582949384a2536532423143212130321043874296928692a382a32163a25393a8a8b7a3b743b7b387618481748173)) = box18838_11_gram14_run0 := by decide +kernel

private theorem box18838_11_gram14_run : box18838_11_gram13_left.bind (run row18838Orientation.signs 26 0x32a99286a36582949384a2536532423143212130321043874296928692a382a32163a25393a8a8b7a3b743b7b387618481748173) = box18838_11_gram14_run0 :=
  box18838_11_gram14_run0_eq

def box18838_11_gram14 : Tree 12 := .close 26 0x32a99286a36582949384a2536532423143212130321043874296928692a382a32163a25393a8a8b7a3b743b7b387618481748173
private theorem box18838_11_gram14_checked : box18838_11_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram14_run (by decide +kernel)

private def box18838_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram13_right.bind (run row18838Orientation.signs 11 0x312032a99286a36565a382a3a25393a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_11_gram15_run0 : Option (Grid 12) := box18838_11_gram15_run0Rows.map Grid.ofRows
private theorem box18838_11_gram15_run0_eq : (box18838_11_gram13_right.bind (run row18838Orientation.signs 11 0x312032a99286a36565a382a3a25393a8a8b7a3b7b387)) = box18838_11_gram15_run0 := by decide +kernel

private theorem box18838_11_gram15_run : box18838_11_gram13_right.bind (run row18838Orientation.signs 11 0x312032a99286a36565a382a3a25393a8a8b7a3b7b387) = box18838_11_gram15_run0 :=
  box18838_11_gram15_run0_eq

def box18838_11_gram15 : Tree 12 := .close 11 0x312032a99286a36565a382a3a25393a8a8b7a3b7b387
private theorem box18838_11_gram15_checked : box18838_11_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram15_run (by decide +kernel)

def box18838_11_gram13 : Tree 12 := .split 3 0xa79864984398 7 8 (104930153172815) box18838_11_gram14 box18838_11_gram15
private theorem box18838_11_gram13_checked : box18838_11_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram13_run box18838_11_gram13_left_eq box18838_11_gram13_right_eq box18838_11_gram14_checked box18838_11_gram15_checked

def box18838_11_gram9 : Tree 12 := .split 4 0xa053a798a3b7b387 8 9 (80576053334763) box18838_11_gram10 box18838_11_gram13
private theorem box18838_11_gram9_checked : box18838_11_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram9_run box18838_11_gram9_left_eq box18838_11_gram9_right_eq box18838_11_gram10_checked box18838_11_gram13_checked

def box18838_11_gram7 : Tree 12 := .split 2 0x61206084 7 8 (94172143994236) box18838_11_gram8 box18838_11_gram9
private theorem box18838_11_gram7_checked : box18838_11_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram7_run box18838_11_gram7_left_eq box18838_11_gram7_right_eq box18838_11_gram8_checked box18838_11_gram9_checked

private def box18838_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398))).map Grid.toRows)
private def box18838_11_gram16_run0 : Option (Grid 12) := box18838_11_gram16_run0Rows.map Grid.ofRows
private theorem box18838_11_gram16_run0_eq : (box18838_11_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398)) = box18838_11_gram16_run0 := by decide +kernel

private theorem box18838_11_gram16_run : box18838_11_gram6_right.bind (run row18838Orientation.signs 4 0x612060846498a398) = box18838_11_gram16_run0 :=
  box18838_11_gram16_run0_eq

private def box18838_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram16_run0 0 0 7 8 (94172143994236) false).map Grid.toRows)
private def box18838_11_gram16_left : Option (Grid 12) := box18838_11_gram16_leftRows.map Grid.ofRows
private theorem box18838_11_gram16_left_eq : splitChild? row18838Orientation.signs box18838_11_gram16_run0 0 0 7 8 (94172143994236) false = box18838_11_gram16_left := by decide +kernel

private def box18838_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram16_run0 0 0 7 8 (94172143994236) true).map Grid.toRows)
private def box18838_11_gram16_right : Option (Grid 12) := box18838_11_gram16_rightRows.map Grid.ofRows
private theorem box18838_11_gram16_right_eq : splitChild? row18838Orientation.signs box18838_11_gram16_run0 0 0 7 8 (94172143994236) true = box18838_11_gram16_right := by decide +kernel

private def box18838_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram16_left.bind (run row18838Orientation.signs 8 0x63212130612032102163618481748173))).map Grid.toRows)
private def box18838_11_gram17_run0 : Option (Grid 12) := box18838_11_gram17_run0Rows.map Grid.ofRows
private theorem box18838_11_gram17_run0_eq : (box18838_11_gram16_left.bind (run row18838Orientation.signs 8 0x63212130612032102163618481748173)) = box18838_11_gram17_run0 := by decide +kernel

private theorem box18838_11_gram17_run : box18838_11_gram16_left.bind (run row18838Orientation.signs 8 0x63212130612032102163618481748173) = box18838_11_gram17_run0 :=
  box18838_11_gram17_run0_eq

def box18838_11_gram17 : Tree 12 := .close 8 0x63212130612032102163618481748173
private theorem box18838_11_gram17_checked : box18838_11_gram17.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram17_run (by decide +kernel)

private def box18838_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram16_right.bind (run row18838Orientation.signs 16 0x4321213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387))).map Grid.toRows)
private def box18838_11_gram18_run0 : Option (Grid 12) := box18838_11_gram18_run0Rows.map Grid.ofRows
private theorem box18838_11_gram18_run0_eq : (box18838_11_gram16_right.bind (run row18838Orientation.signs 16 0x4321213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387)) = box18838_11_gram18_run0 := by decide +kernel

private theorem box18838_11_gram18_run : box18838_11_gram16_right.bind (run row18838Orientation.signs 16 0x4321213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387) = box18838_11_gram18_run0 :=
  box18838_11_gram18_run0_eq

def box18838_11_gram18 : Tree 12 := .close 16 0x4321213032a843b682964296928692a382a3a253b6a893a8a8b7a3b7a798b387
private theorem box18838_11_gram18_checked : box18838_11_gram18.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram18_run (by decide +kernel)

def box18838_11_gram16 : Tree 12 := .split 4 0x612060846498a398 7 8 (94172143994236) box18838_11_gram17 box18838_11_gram18
private theorem box18838_11_gram16_checked : box18838_11_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram16_run box18838_11_gram16_left_eq box18838_11_gram16_right_eq box18838_11_gram17_checked box18838_11_gram18_checked

def box18838_11_gram6 : Tree 12 := .split 1 0xa798 8 9 (91592069920696) box18838_11_gram7 box18838_11_gram16
private theorem box18838_11_gram6_checked : box18838_11_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram6_run box18838_11_gram6_left_eq box18838_11_gram6_right_eq box18838_11_gram7_checked box18838_11_gram16_checked

def box18838_11_gram4 : Tree 12 := .split 1 0x6498 7 8 (72656125637078) box18838_11_gram5 box18838_11_gram6
private theorem box18838_11_gram4_checked : box18838_11_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram4_run box18838_11_gram4_left_eq box18838_11_gram4_right_eq box18838_11_gram5_checked box18838_11_gram6_checked

def box18838_11_gram2 : Tree 12 := .split 1 0x7083 8 9 (69560036748830) box18838_11_gram3 box18838_11_gram4
private theorem box18838_11_gram2_checked : box18838_11_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram2_run box18838_11_gram2_left_eq box18838_11_gram2_right_eq box18838_11_gram3_checked box18838_11_gram4_checked

private theorem box18838_11_gram19_run : box18838_11_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_11_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_11_gram1_right

private def box18838_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram1_right 0 0 8 9 (69560036748830) false).map Grid.toRows)
private def box18838_11_gram19_left : Option (Grid 12) := box18838_11_gram19_leftRows.map Grid.ofRows
private theorem box18838_11_gram19_left_eq : splitChild? row18838Orientation.signs box18838_11_gram1_right 0 0 8 9 (69560036748830) false = box18838_11_gram19_left := by decide +kernel

private def box18838_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram1_right 0 0 8 9 (69560036748830) true).map Grid.toRows)
private def box18838_11_gram19_right : Option (Grid 12) := box18838_11_gram19_rightRows.map Grid.ofRows
private theorem box18838_11_gram19_right_eq : splitChild? row18838Orientation.signs box18838_11_gram1_right 0 0 8 9 (69560036748830) true = box18838_11_gram19_right := by decide +kernel

private def box18838_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram19_left.bind (run row18838Orientation.signs 4 0x9864649898646498))).map Grid.toRows)
private def box18838_11_gram20_run0 : Option (Grid 12) := box18838_11_gram20_run0Rows.map Grid.ofRows
private theorem box18838_11_gram20_run0_eq : (box18838_11_gram19_left.bind (run row18838Orientation.signs 4 0x9864649898646498)) = box18838_11_gram20_run0 := by decide +kernel

private theorem box18838_11_gram20_run : box18838_11_gram19_left.bind (run row18838Orientation.signs 4 0x9864649898646498) = box18838_11_gram20_run0 :=
  box18838_11_gram20_run0_eq

def box18838_11_gram20 : Tree 12 := .close 4 0x9864649898646498
private theorem box18838_11_gram20_checked : box18838_11_gram20.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram20_run (by decide +kernel)

private def box18838_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram19_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_11_gram21_run0 : Option (Grid 12) := box18838_11_gram21_run0Rows.map Grid.ofRows
private theorem box18838_11_gram21_run0_eq : (box18838_11_gram19_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_11_gram21_run0 := by decide +kernel

private theorem box18838_11_gram21_run : box18838_11_gram19_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_11_gram21_run0 :=
  box18838_11_gram21_run0_eq

private def box18838_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram21_run0 0 0 7 8 (158555757529422) false).map Grid.toRows)
private def box18838_11_gram21_left : Option (Grid 12) := box18838_11_gram21_leftRows.map Grid.ofRows
private theorem box18838_11_gram21_left_eq : splitChild? row18838Orientation.signs box18838_11_gram21_run0 0 0 7 8 (158555757529422) false = box18838_11_gram21_left := by decide +kernel

private def box18838_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram21_run0 0 0 7 8 (158555757529422) true).map Grid.toRows)
private def box18838_11_gram21_right : Option (Grid 12) := box18838_11_gram21_rightRows.map Grid.ofRows
private theorem box18838_11_gram21_right_eq : splitChild? row18838Orientation.signs box18838_11_gram21_run0 0 0 7 8 (158555757529422) true = box18838_11_gram21_right := by decide +kernel

private theorem box18838_11_gram22_run : box18838_11_gram21_left.bind (run row18838Orientation.signs 0 0x0) = box18838_11_gram21_left :=
  run_from_zero row18838Orientation.signs 0 box18838_11_gram21_left

private def box18838_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram21_left 0 0 8 9 (91592069920696) false).map Grid.toRows)
private def box18838_11_gram22_left : Option (Grid 12) := box18838_11_gram22_leftRows.map Grid.ofRows
private theorem box18838_11_gram22_left_eq : splitChild? row18838Orientation.signs box18838_11_gram21_left 0 0 8 9 (91592069920696) false = box18838_11_gram22_left := by decide +kernel

private def box18838_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram21_left 0 0 8 9 (91592069920696) true).map Grid.toRows)
private def box18838_11_gram22_right : Option (Grid 12) := box18838_11_gram22_rightRows.map Grid.ofRows
private theorem box18838_11_gram22_right_eq : splitChild? row18838Orientation.signs box18838_11_gram21_left 0 0 8 9 (91592069920696) true = box18838_11_gram22_right := by decide +kernel

private def box18838_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram22_left.bind (run row18838Orientation.signs 1 0x6498))).map Grid.toRows)
private def box18838_11_gram23_run0 : Option (Grid 12) := box18838_11_gram23_run0Rows.map Grid.ofRows
private theorem box18838_11_gram23_run0_eq : (box18838_11_gram22_left.bind (run row18838Orientation.signs 1 0x6498)) = box18838_11_gram23_run0 := by decide +kernel

private theorem box18838_11_gram23_run : box18838_11_gram22_left.bind (run row18838Orientation.signs 1 0x6498) = box18838_11_gram23_run0 :=
  box18838_11_gram23_run0_eq

private def box18838_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram23_run0 0 0 7 8 (137121959940408) false).map Grid.toRows)
private def box18838_11_gram23_left : Option (Grid 12) := box18838_11_gram23_leftRows.map Grid.ofRows
private theorem box18838_11_gram23_left_eq : splitChild? row18838Orientation.signs box18838_11_gram23_run0 0 0 7 8 (137121959940408) false = box18838_11_gram23_left := by decide +kernel

private def box18838_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_11_gram23_run0 0 0 7 8 (137121959940408) true).map Grid.toRows)
private def box18838_11_gram23_right : Option (Grid 12) := box18838_11_gram23_rightRows.map Grid.ofRows
private theorem box18838_11_gram23_right_eq : splitChild? row18838Orientation.signs box18838_11_gram23_run0 0 0 7 8 (137121959940408) true = box18838_11_gram23_right := by decide +kernel

private def box18838_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram23_left.bind (run row18838Orientation.signs 21 0x74327241324142314321213072a8729843b632a682964296928692a382a3a253b6a893a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_11_gram24_run0 : Option (Grid 12) := box18838_11_gram24_run0Rows.map Grid.ofRows
private theorem box18838_11_gram24_run0_eq : (box18838_11_gram23_left.bind (run row18838Orientation.signs 21 0x74327241324142314321213072a8729843b632a682964296928692a382a3a253b6a893a8a8b7a3b7b387)) = box18838_11_gram24_run0 := by decide +kernel

private theorem box18838_11_gram24_run : box18838_11_gram23_left.bind (run row18838Orientation.signs 21 0x74327241324142314321213072a8729843b632a682964296928692a382a3a253b6a893a8a8b7a3b7b387) = box18838_11_gram24_run0 :=
  box18838_11_gram24_run0_eq

def box18838_11_gram24 : Tree 12 := .close 21 0x74327241324142314321213072a8729843b632a682964296928692a382a3a253b6a893a8a8b7a3b7b387
private theorem box18838_11_gram24_checked : box18838_11_gram24.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box18838_11_gram24_run (by decide +kernel)

private def box18838_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram23_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_11_gram25_run0 : Option (Grid 12) := box18838_11_gram25_run0Rows.map Grid.ofRows
private theorem box18838_11_gram25_run0_eq : (box18838_11_gram23_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_11_gram25_run0 := by decide +kernel

private theorem box18838_11_gram25_run : box18838_11_gram23_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_11_gram25_run0 :=
  box18838_11_gram25_run0_eq

def box18838_11_gram25 : Tree 12 := .close 1 0x9087
private theorem box18838_11_gram25_checked : box18838_11_gram25.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram25_run (by decide +kernel)

def box18838_11_gram23 : Tree 12 := .split 1 0x6498 7 8 (137121959940408) box18838_11_gram24 box18838_11_gram25
private theorem box18838_11_gram23_checked : box18838_11_gram23.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram23_run box18838_11_gram23_left_eq box18838_11_gram23_right_eq box18838_11_gram24_checked box18838_11_gram25_checked

private def box18838_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram22_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_11_gram26_run0 : Option (Grid 12) := box18838_11_gram26_run0Rows.map Grid.ofRows
private theorem box18838_11_gram26_run0_eq : (box18838_11_gram22_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_11_gram26_run0 := by decide +kernel

private theorem box18838_11_gram26_run : box18838_11_gram22_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_11_gram26_run0 :=
  box18838_11_gram26_run0_eq

def box18838_11_gram26 : Tree 12 := .close 1 0x9087
private theorem box18838_11_gram26_checked : box18838_11_gram26.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram26_run (by decide +kernel)

def box18838_11_gram22 : Tree 12 := .split 0 0x0 8 9 (91592069920696) box18838_11_gram23 box18838_11_gram26
private theorem box18838_11_gram22_checked : box18838_11_gram22.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram22_run box18838_11_gram22_left_eq box18838_11_gram22_right_eq box18838_11_gram23_checked box18838_11_gram26_checked

private def box18838_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram21_right.bind (run row18838Orientation.signs 2 0x98767684))).map Grid.toRows)
private def box18838_11_gram27_run0 : Option (Grid 12) := box18838_11_gram27_run0Rows.map Grid.ofRows
private theorem box18838_11_gram27_run0_eq : (box18838_11_gram21_right.bind (run row18838Orientation.signs 2 0x98767684)) = box18838_11_gram27_run0 := by decide +kernel

private theorem box18838_11_gram27_run : box18838_11_gram21_right.bind (run row18838Orientation.signs 2 0x98767684) = box18838_11_gram27_run0 :=
  box18838_11_gram27_run0_eq

def box18838_11_gram27 : Tree 12 := .close 2 0x98767684
private theorem box18838_11_gram27_checked : box18838_11_gram27.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram27_run (by decide +kernel)

def box18838_11_gram21 : Tree 12 := .split 1 0xa798 7 8 (158555757529422) box18838_11_gram22 box18838_11_gram27
private theorem box18838_11_gram21_checked : box18838_11_gram21.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram21_run box18838_11_gram21_left_eq box18838_11_gram21_right_eq box18838_11_gram22_checked box18838_11_gram27_checked

def box18838_11_gram19 : Tree 12 := .split 0 0x0 8 9 (69560036748830) box18838_11_gram20 box18838_11_gram21
private theorem box18838_11_gram19_checked : box18838_11_gram19.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_11_gram19_run box18838_11_gram19_left_eq box18838_11_gram19_right_eq box18838_11_gram20_checked box18838_11_gram21_checked

def box18838_11_gram1 : Tree 12 := .split 23 0x6532502121303210a365a26521536532603221303210215321303210215321303210215321303210215321303210 7 8 (115688162351394) box18838_11_gram2 box18838_11_gram19
private theorem box18838_11_gram1_checked : box18838_11_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_11_gram1_run box18838_11_gram1_left_eq box18838_11_gram1_right_eq box18838_11_gram2_checked box18838_11_gram19_checked

private def box18838_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_11_gram0_right.bind (run row18838Orientation.signs 30 0x312032a8a3978296a89321939230932093a89286918482a3a8938193932093a89286908498a382a3a893a2533210a3b7a265a798b398a39893869083))).map Grid.toRows)
private def box18838_11_gram28_run0 : Option (Grid 12) := box18838_11_gram28_run0Rows.map Grid.ofRows
private theorem box18838_11_gram28_run0_eq : (box18838_11_gram0_right.bind (run row18838Orientation.signs 30 0x312032a8a3978296a89321939230932093a89286918482a3a8938193932093a89286908498a382a3a893a2533210a3b7a265a798b398a39893869083)) = box18838_11_gram28_run0 := by decide +kernel

private theorem box18838_11_gram28_run : box18838_11_gram0_right.bind (run row18838Orientation.signs 30 0x312032a8a3978296a89321939230932093a89286918482a3a8938193932093a89286908498a382a3a893a2533210a3b7a265a798b398a39893869083) = box18838_11_gram28_run0 :=
  box18838_11_gram28_run0_eq

def box18838_11_gram28 : Tree 12 := .close 30 0x312032a8a3978296a89321939230932093a89286918482a3a8938193932093a89286908498a382a3a893a2533210a3b7a265a798b398a39893869083
private theorem box18838_11_gram28_checked : box18838_11_gram28.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_11_gram28_run (by decide +kernel)

def box18838_11_gram0 : Tree 12 := .split 21 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130a386 8 9 (113624103092562) box18838_11_gram1 box18838_11_gram28
private theorem box18838_11_gram0_checked : box18838_11_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_11_start = true :=
  Tree.checkToFrom_split_eq box18838_11_gram0_run box18838_11_gram0_left_eq box18838_11_gram0_right_eq box18838_11_gram1_checked box18838_11_gram28_checked

def box18838_11 : CoherenceTree 12 := .box box18838_11_gram0

theorem box18838_11_checked : box18838_11.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18838_11_gram0)
    box18838_11_start_eq box18838_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
