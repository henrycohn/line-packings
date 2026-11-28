module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23832_13_start : Option (Grid 12) := box23832_13_startRows.map Grid.ofRows
private theorem box23832_13_start_eq : (some (angleStart row23832Pattern row23832Cuts (209329421742506, 209698857649439))) = box23832_13_start := by decide +kernel

private def box23832_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_start.bind (run row23832Orientation.signs 18 0xb13221303210b25321532130321021532130321021303210b2852185619485b3b0932130))).map Grid.toRows)
private def box23832_13_gram0_run0 : Option (Grid 12) := box23832_13_gram0_run0Rows.map Grid.ofRows
private theorem box23832_13_gram0_run0_eq : (box23832_13_start.bind (run row23832Orientation.signs 18 0xb13221303210b25321532130321021532130321021303210b2852185619485b3b0932130)) = box23832_13_gram0_run0 := by decide +kernel

private theorem box23832_13_gram0_run : box23832_13_start.bind (run row23832Orientation.signs 18 0xb13221303210b25321532130321021532130321021303210b2852185619485b3b0932130) = box23832_13_gram0_run0 :=
  box23832_13_gram0_run0_eq

private def box23832_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram0_run0 0 0 1 11 (104644277893714) false).map Grid.toRows)
private def box23832_13_gram0_left : Option (Grid 12) := box23832_13_gram0_leftRows.map Grid.ofRows
private theorem box23832_13_gram0_left_eq : splitChild? row23832Orientation.signs box23832_13_gram0_run0 0 0 1 11 (104644277893714) false = box23832_13_gram0_left := by decide +kernel

private def box23832_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram0_run0 0 0 1 11 (104644277893714) true).map Grid.toRows)
private def box23832_13_gram0_right : Option (Grid 12) := box23832_13_gram0_rightRows.map Grid.ofRows
private theorem box23832_13_gram0_right_eq : splitChild? row23832Orientation.signs box23832_13_gram0_run0 0 0 1 11 (104644277893714) true = box23832_13_gram0_right := by decide +kernel

private def box23832_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210))).map Grid.toRows)
private def box23832_13_gram1_run0 : Option (Grid 12) := box23832_13_gram1_run0Rows.map Grid.ofRows
private theorem box23832_13_gram1_run0_eq : (box23832_13_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210)) = box23832_13_gram1_run0 := by decide +kernel

private theorem box23832_13_gram1_run : box23832_13_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210) = box23832_13_gram1_run0 :=
  box23832_13_gram1_run0_eq

def box23832_13_gram1 : Tree 12 := .close 7 0x10b3b052b231b031502121303210
private theorem box23832_13_gram1_checked : box23832_13_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_13_gram1_run (by decide +kernel)

private def box23832_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram0_right.bind (run row23832Orientation.signs 2 0x809191b3))).map Grid.toRows)
private def box23832_13_gram2_run0 : Option (Grid 12) := box23832_13_gram2_run0Rows.map Grid.ofRows
private theorem box23832_13_gram2_run0_eq : (box23832_13_gram0_right.bind (run row23832Orientation.signs 2 0x809191b3)) = box23832_13_gram2_run0 := by decide +kernel

private theorem box23832_13_gram2_run : box23832_13_gram0_right.bind (run row23832Orientation.signs 2 0x809191b3) = box23832_13_gram2_run0 :=
  box23832_13_gram2_run0_eq

private def box23832_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram2_run0 0 0 1 11 (131295611156380) false).map Grid.toRows)
private def box23832_13_gram2_left : Option (Grid 12) := box23832_13_gram2_leftRows.map Grid.ofRows
private theorem box23832_13_gram2_left_eq : splitChild? row23832Orientation.signs box23832_13_gram2_run0 0 0 1 11 (131295611156380) false = box23832_13_gram2_left := by decide +kernel

private def box23832_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram2_run0 0 0 1 11 (131295611156380) true).map Grid.toRows)
private def box23832_13_gram2_right : Option (Grid 12) := box23832_13_gram2_rightRows.map Grid.ofRows
private theorem box23832_13_gram2_right_eq : splitChild? row23832Orientation.signs box23832_13_gram2_run0 0 0 1 11 (131295611156380) true = box23832_13_gram2_right := by decide +kernel

private def box23832_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram2_left.bind (run row23832Orientation.signs 2 0x21b5b253))).map Grid.toRows)
private def box23832_13_gram3_run0 : Option (Grid 12) := box23832_13_gram3_run0Rows.map Grid.ofRows
private theorem box23832_13_gram3_run0_eq : (box23832_13_gram2_left.bind (run row23832Orientation.signs 2 0x21b5b253)) = box23832_13_gram3_run0 := by decide +kernel

private theorem box23832_13_gram3_run : box23832_13_gram2_left.bind (run row23832Orientation.signs 2 0x21b5b253) = box23832_13_gram3_run0 :=
  box23832_13_gram3_run0_eq

private def box23832_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram3_run0 0 0 1 11 (117969944525047) false).map Grid.toRows)
private def box23832_13_gram3_left : Option (Grid 12) := box23832_13_gram3_leftRows.map Grid.ofRows
private theorem box23832_13_gram3_left_eq : splitChild? row23832Orientation.signs box23832_13_gram3_run0 0 0 1 11 (117969944525047) false = box23832_13_gram3_left := by decide +kernel

private def box23832_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram3_run0 0 0 1 11 (117969944525047) true).map Grid.toRows)
private def box23832_13_gram3_right : Option (Grid 12) := box23832_13_gram3_rightRows.map Grid.ofRows
private theorem box23832_13_gram3_right_eq : splitChild? row23832Orientation.signs box23832_13_gram3_run0 0 0 1 11 (117969944525047) true = box23832_13_gram3_right := by decide +kernel

private def box23832_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram3_left.bind (run row23832Orientation.signs 9 0x21b5b2312130321021b5b25353b121303210))).map Grid.toRows)
private def box23832_13_gram4_run0 : Option (Grid 12) := box23832_13_gram4_run0Rows.map Grid.ofRows
private theorem box23832_13_gram4_run0_eq : (box23832_13_gram3_left.bind (run row23832Orientation.signs 9 0x21b5b2312130321021b5b25353b121303210)) = box23832_13_gram4_run0 := by decide +kernel

private theorem box23832_13_gram4_run : box23832_13_gram3_left.bind (run row23832Orientation.signs 9 0x21b5b2312130321021b5b25353b121303210) = box23832_13_gram4_run0 :=
  box23832_13_gram4_run0_eq

def box23832_13_gram4 : Tree 12 := .close 9 0x21b5b2312130321021b5b25353b121303210
private theorem box23832_13_gram4_checked : box23832_13_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_13_gram4_run (by decide +kernel)

private def box23832_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram3_right.bind (run row23832Orientation.signs 5 0xa541a19454b150213210))).map Grid.toRows)
private def box23832_13_gram5_run0 : Option (Grid 12) := box23832_13_gram5_run0Rows.map Grid.ofRows
private theorem box23832_13_gram5_run0_eq : (box23832_13_gram3_right.bind (run row23832Orientation.signs 5 0xa541a19454b150213210)) = box23832_13_gram5_run0 := by decide +kernel

private theorem box23832_13_gram5_run : box23832_13_gram3_right.bind (run row23832Orientation.signs 5 0xa541a19454b150213210) = box23832_13_gram5_run0 :=
  box23832_13_gram5_run0_eq

private def box23832_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram5_run0 0 0 1 11 (124632777840713) false).map Grid.toRows)
private def box23832_13_gram5_left : Option (Grid 12) := box23832_13_gram5_leftRows.map Grid.ofRows
private theorem box23832_13_gram5_left_eq : splitChild? row23832Orientation.signs box23832_13_gram5_run0 0 0 1 11 (124632777840713) false = box23832_13_gram5_left := by decide +kernel

private def box23832_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram5_run0 0 0 1 11 (124632777840713) true).map Grid.toRows)
private def box23832_13_gram5_right : Option (Grid 12) := box23832_13_gram5_rightRows.map Grid.ofRows
private theorem box23832_13_gram5_right_eq : splitChild? row23832Orientation.signs box23832_13_gram5_run0 0 0 1 11 (124632777840713) true = box23832_13_gram5_right := by decide +kernel

private def box23832_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram5_left.bind (run row23832Orientation.signs 2 0x2130b051))).map Grid.toRows)
private def box23832_13_gram6_run0 : Option (Grid 12) := box23832_13_gram6_run0Rows.map Grid.ofRows
private theorem box23832_13_gram6_run0_eq : (box23832_13_gram5_left.bind (run row23832Orientation.signs 2 0x2130b051)) = box23832_13_gram6_run0 := by decide +kernel

private theorem box23832_13_gram6_run : box23832_13_gram5_left.bind (run row23832Orientation.signs 2 0x2130b051) = box23832_13_gram6_run0 :=
  box23832_13_gram6_run0_eq

private def box23832_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram6_run0 0 0 1 11 (121301361182880) false).map Grid.toRows)
private def box23832_13_gram6_left : Option (Grid 12) := box23832_13_gram6_leftRows.map Grid.ofRows
private theorem box23832_13_gram6_left_eq : splitChild? row23832Orientation.signs box23832_13_gram6_run0 0 0 1 11 (121301361182880) false = box23832_13_gram6_left := by decide +kernel

private def box23832_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram6_run0 0 0 1 11 (121301361182880) true).map Grid.toRows)
private def box23832_13_gram6_right : Option (Grid 12) := box23832_13_gram6_rightRows.map Grid.ofRows
private theorem box23832_13_gram6_right_eq : splitChild? row23832Orientation.signs box23832_13_gram6_run0 0 0 1 11 (121301361182880) true = box23832_13_gram6_right := by decide +kernel

private def box23832_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram6_left.bind (run row23832Orientation.signs 32 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2753243b1a89186918451b251405161b0b6906490619081302130321043b591b521b57385a19495b385b394b381b390b380b39583b25354b153b143b150b1b031))).map Grid.toRows)
private def box23832_13_gram7_run0 : Option (Grid 12) := box23832_13_gram7_run0Rows.map Grid.ofRows
private theorem box23832_13_gram7_run0_eq : (box23832_13_gram6_left.bind (run row23832Orientation.signs 32 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2753243b1a89186918451b251405161b0b6906490619081302130321043b591b521b57385a19495b385b394b381b390b380b39583b25354b153b143b150b1b031)) = box23832_13_gram7_run0 := by decide +kernel

private def box23832_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram7_run0.bind (run row23832Orientation.signs 26 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2))).map Grid.toRows)
private def box23832_13_gram7_run32 : Option (Grid 12) := box23832_13_gram7_run32Rows.map Grid.ofRows
private theorem box23832_13_gram7_run32_eq : (box23832_13_gram7_run0.bind (run row23832Orientation.signs 26 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2)) = box23832_13_gram7_run32 := by decide +kernel

private theorem box23832_13_gram7_run : box23832_13_gram6_left.bind (run row23832Orientation.signs 58 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2753243b1a89186918451b251405161b0b6906490619081302130321043b591b521b57385a19495b385b394b381b390b380b39583b25354b153b143b150b1b031) = box23832_13_gram7_run32 :=
  run_from_eq row23832Orientation.signs 32 26 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2753243b1a89186918451b251405161b0b6906490619081302130321043b591b521b57385a19495b385b394b381b390b380b39583b25354b153b143b150b1b031 box23832_13_gram7_run0_eq (box23832_13_gram7_run32_eq)

def box23832_13_gram7 : Tree 12 := .close 58 0xa875a894a584a964a864753294b1869164b061b0b690b640321064a8a58621b57385a875a58484b391b381b3b25365b261b260b2753243b1a89186918451b251405161b0b6906490619081302130321043b591b521b57385a19495b385b394b381b390b380b39583b25354b153b143b150b1b031
private theorem box23832_13_gram7_checked : box23832_13_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box23832_13_gram7_run (by decide +kernel)

private def box23832_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram6_right.bind (run row23832Orientation.signs 14 0x3240a894a39484b39083425384514351405180b354b153b143b1b031))).map Grid.toRows)
private def box23832_13_gram8_run0 : Option (Grid 12) := box23832_13_gram8_run0Rows.map Grid.ofRows
private theorem box23832_13_gram8_run0_eq : (box23832_13_gram6_right.bind (run row23832Orientation.signs 14 0x3240a894a39484b39083425384514351405180b354b153b143b1b031)) = box23832_13_gram8_run0 := by decide +kernel

private theorem box23832_13_gram8_run : box23832_13_gram6_right.bind (run row23832Orientation.signs 14 0x3240a894a39484b39083425384514351405180b354b153b143b1b031) = box23832_13_gram8_run0 :=
  box23832_13_gram8_run0_eq

private def box23832_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram8_run0 0 0 1 11 (122967069511796) false).map Grid.toRows)
private def box23832_13_gram8_left : Option (Grid 12) := box23832_13_gram8_leftRows.map Grid.ofRows
private theorem box23832_13_gram8_left_eq : splitChild? row23832Orientation.signs box23832_13_gram8_run0 0 0 1 11 (122967069511796) false = box23832_13_gram8_left := by decide +kernel

private def box23832_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram8_run0 0 0 1 11 (122967069511796) true).map Grid.toRows)
private def box23832_13_gram8_right : Option (Grid 12) := box23832_13_gram8_rightRows.map Grid.ofRows
private theorem box23832_13_gram8_right_eq : splitChild? row23832Orientation.signs box23832_13_gram8_run0 0 0 1 11 (122967069511796) true = box23832_13_gram8_right := by decide +kernel

private def box23832_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram8_left.bind (run row23832Orientation.signs 20 0x9083a243a3724051a54121b57385a894a19485b394b391b380b3b25354b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_13_gram9_run0 : Option (Grid 12) := box23832_13_gram9_run0Rows.map Grid.ofRows
private theorem box23832_13_gram9_run0_eq : (box23832_13_gram8_left.bind (run row23832Orientation.signs 20 0x9083a243a3724051a54121b57385a894a19485b394b391b380b3b25354b153b143b150b1b051b031)) = box23832_13_gram9_run0 := by decide +kernel

private theorem box23832_13_gram9_run : box23832_13_gram8_left.bind (run row23832Orientation.signs 20 0x9083a243a3724051a54121b57385a894a19485b394b391b380b3b25354b153b143b150b1b051b031) = box23832_13_gram9_run0 :=
  box23832_13_gram9_run0_eq

private def box23832_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram9_run0 0 0 0 11 (19649298914399) false).map Grid.toRows)
private def box23832_13_gram9_left : Option (Grid 12) := box23832_13_gram9_leftRows.map Grid.ofRows
private theorem box23832_13_gram9_left_eq : splitChild? row23832Orientation.signs box23832_13_gram9_run0 0 0 0 11 (19649298914399) false = box23832_13_gram9_left := by decide +kernel

private def box23832_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_13_gram9_run0 0 0 0 11 (19649298914399) true).map Grid.toRows)
private def box23832_13_gram9_right : Option (Grid 12) := box23832_13_gram9_rightRows.map Grid.ofRows
private theorem box23832_13_gram9_right_eq : splitChild? row23832Orientation.signs box23832_13_gram9_run0 0 0 0 11 (19649298914399) true = box23832_13_gram9_right := by decide +kernel

private def box23832_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram9_left.bind (run row23832Orientation.signs 23 0x94a6a985a875a58495b385b384b353b143b19541534164b043b0b690a875a894a58484b360b2b03194b043b0b690))).map Grid.toRows)
private def box23832_13_gram10_run0 : Option (Grid 12) := box23832_13_gram10_run0Rows.map Grid.ofRows
private theorem box23832_13_gram10_run0_eq : (box23832_13_gram9_left.bind (run row23832Orientation.signs 23 0x94a6a985a875a58495b385b384b353b143b19541534164b043b0b690a875a894a58484b360b2b03194b043b0b690)) = box23832_13_gram10_run0 := by decide +kernel

private theorem box23832_13_gram10_run : box23832_13_gram9_left.bind (run row23832Orientation.signs 23 0x94a6a985a875a58495b385b384b353b143b19541534164b043b0b690a875a894a58484b360b2b03194b043b0b690) = box23832_13_gram10_run0 :=
  box23832_13_gram10_run0_eq

def box23832_13_gram10 : Tree 12 := .close 23 0x94a6a985a875a58495b385b384b353b143b19541534164b043b0b690a875a894a58484b360b2b03194b043b0b690
private theorem box23832_13_gram10_checked : box23832_13_gram10.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box23832_13_gram10_run (by decide +kernel)

private def box23832_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram9_right.bind (run row23832Orientation.signs 18 0x60a4a094a964a07264b0b690709490b3a24360b2a37240b1b03143b042b032b0b690b210))).map Grid.toRows)
private def box23832_13_gram11_run0 : Option (Grid 12) := box23832_13_gram11_run0Rows.map Grid.ofRows
private theorem box23832_13_gram11_run0_eq : (box23832_13_gram9_right.bind (run row23832Orientation.signs 18 0x60a4a094a964a07264b0b690709490b3a24360b2a37240b1b03143b042b032b0b690b210)) = box23832_13_gram11_run0 := by decide +kernel

private theorem box23832_13_gram11_run : box23832_13_gram9_right.bind (run row23832Orientation.signs 18 0x60a4a094a964a07264b0b690709490b3a24360b2a37240b1b03143b042b032b0b690b210) = box23832_13_gram11_run0 :=
  box23832_13_gram11_run0_eq

def box23832_13_gram11 : Tree 12 := .close 18 0x60a4a094a964a07264b0b690709490b3a24360b2a37240b1b03143b042b032b0b690b210
private theorem box23832_13_gram11_checked : box23832_13_gram11.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box23832_13_gram11_run (by decide +kernel)

def box23832_13_gram9 : Tree 12 := .split 20 0x9083a243a3724051a54121b57385a894a19485b394b391b380b3b25354b153b143b150b1b051b031 0 11 (19649298914399) box23832_13_gram10 box23832_13_gram11
private theorem box23832_13_gram9_checked : box23832_13_gram9.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box23832_13_gram9_run box23832_13_gram9_left_eq box23832_13_gram9_right_eq box23832_13_gram10_checked box23832_13_gram11_checked

private def box23832_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram8_right.bind (run row23832Orientation.signs 32 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b384b382b39083b253425360b243514051b6903240a0867385a875a1b4a8947094a58485b394b384b391b381b380b3b2534253a54354b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_13_gram12_run0 : Option (Grid 12) := box23832_13_gram12_run0Rows.map Grid.ofRows
private theorem box23832_13_gram12_run0_eq : (box23832_13_gram8_right.bind (run row23832Orientation.signs 32 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b384b382b39083b253425360b243514051b6903240a0867385a875a1b4a8947094a58485b394b384b391b381b380b3b2534253a54354b153b143b150b1b051b031)) = box23832_13_gram12_run0 := by decide +kernel

private def box23832_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram12_run0.bind (run row23832Orientation.signs 32 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b3))).map Grid.toRows)
private def box23832_13_gram12_run32 : Option (Grid 12) := box23832_13_gram12_run32Rows.map Grid.ofRows
private theorem box23832_13_gram12_run32_eq : (box23832_13_gram12_run0.bind (run row23832Orientation.signs 32 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b3)) = box23832_13_gram12_run32 := by decide +kernel

private def box23832_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram12_run32.bind (run row23832Orientation.signs 4 0xa086a875a094a584))).map Grid.toRows)
private def box23832_13_gram12_run64 : Option (Grid 12) := box23832_13_gram12_run64Rows.map Grid.ofRows
private theorem box23832_13_gram12_run64_eq : (box23832_13_gram12_run32.bind (run row23832Orientation.signs 4 0xa086a875a094a584)) = box23832_13_gram12_run64 := by decide +kernel

private theorem box23832_13_gram12_run : box23832_13_gram8_right.bind (run row23832Orientation.signs 68 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b384b382b39083b253425360b243514051b6903240a0867385a875a1b4a8947094a58485b394b384b391b381b380b3b2534253a54354b153b143b150b1b051b031) = box23832_13_gram12_run64 :=
  run_from_eq row23832Orientation.signs 32 36 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b384b382b39083b253425360b243514051b6903240a0867385a875a1b4a8947094a58485b394b384b391b381b380b3b2534253a54354b153b143b150b1b051b031 box23832_13_gram12_run0_eq (run_from_eq row23832Orientation.signs 32 4 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b3 box23832_13_gram12_run32_eq (box23832_13_gram12_run64_eq))

def box23832_13_gram12 : Tree 12 := .close 68 0xa086a875a094a5846052a8918691654164a064906190a96061a8a186a1b4a09460b2b6906190ba60a960a04360b2a072a0b1a091b690a9b8a385a875a375a194ba84a584a28494b384b382b39083b253425360b243514051b6903240a0867385a875a1b4a8947094a58485b394b384b391b381b380b3b2534253a54354b153b143b150b1b051b031
private theorem box23832_13_gram12_checked : box23832_13_gram12.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box23832_13_gram12_run (by decide +kernel)

def box23832_13_gram8 : Tree 12 := .split 14 0x3240a894a39484b39083425384514351405180b354b153b143b1b031 1 11 (122967069511796) box23832_13_gram9 box23832_13_gram12
private theorem box23832_13_gram8_checked : box23832_13_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box23832_13_gram8_run box23832_13_gram8_left_eq box23832_13_gram8_right_eq box23832_13_gram9_checked box23832_13_gram12_checked

def box23832_13_gram6 : Tree 12 := .split 2 0x2130b051 1 11 (121301361182880) box23832_13_gram7 box23832_13_gram8
private theorem box23832_13_gram6_checked : box23832_13_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box23832_13_gram6_run box23832_13_gram6_left_eq box23832_13_gram6_right_eq box23832_13_gram7_checked box23832_13_gram8_checked

private def box23832_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram5_right.bind (run row23832Orientation.signs 32 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584a28494b39083b2538253425360b24351405132b0b690a086a875a1b4a894a3947094a58485b394b384b391b381b390b380b38453b25354b153b143b150b1b031))).map Grid.toRows)
private def box23832_13_gram13_run0 : Option (Grid 12) := box23832_13_gram13_run0Rows.map Grid.ofRows
private theorem box23832_13_gram13_run0_eq : (box23832_13_gram5_right.bind (run row23832Orientation.signs 32 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584a28494b39083b2538253425360b24351405132b0b690a086a875a1b4a894a3947094a58485b394b384b391b381b390b380b38453b25354b153b143b150b1b031)) = box23832_13_gram13_run0 := by decide +kernel

private def box23832_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram13_run0.bind (run row23832Orientation.signs 15 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584))).map Grid.toRows)
private def box23832_13_gram13_run32 : Option (Grid 12) := box23832_13_gram13_run32Rows.map Grid.ofRows
private theorem box23832_13_gram13_run32_eq : (box23832_13_gram13_run0.bind (run row23832Orientation.signs 15 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584)) = box23832_13_gram13_run32 := by decide +kernel

private theorem box23832_13_gram13_run : box23832_13_gram5_right.bind (run row23832Orientation.signs 47 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584a28494b39083b2538253425360b24351405132b0b690a086a875a1b4a894a3947094a58485b394b384b391b381b390b380b38453b25354b153b143b150b1b031) = box23832_13_gram13_run32 :=
  run_from_eq row23832Orientation.signs 32 15 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584a28494b39083b2538253425360b24351405132b0b690a086a875a1b4a894a3947094a58485b394b384b391b381b390b380b38453b25354b153b143b150b1b031 box23832_13_gram13_run0_eq (box23832_13_gram13_run32_eq)

def box23832_13_gram13 : Tree 12 := .close 47 0x40a6a086a064a04360b2a0728691a091b69064906190a9b8a385a875a584a28494b39083b2538253425360b24351405132b0b690a086a875a1b4a894a3947094a58485b394b384b391b381b390b380b38453b25354b153b143b150b1b031
private theorem box23832_13_gram13_checked : box23832_13_gram13.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_13_gram13_run (by decide +kernel)

def box23832_13_gram5 : Tree 12 := .split 5 0xa541a19454b150213210 1 11 (124632777840713) box23832_13_gram6 box23832_13_gram13
private theorem box23832_13_gram5_checked : box23832_13_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_13_gram5_run box23832_13_gram5_left_eq box23832_13_gram5_right_eq box23832_13_gram6_checked box23832_13_gram13_checked

def box23832_13_gram3 : Tree 12 := .split 2 0x21b5b253 1 11 (117969944525047) box23832_13_gram4 box23832_13_gram5
private theorem box23832_13_gram3_checked : box23832_13_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_13_gram3_run box23832_13_gram3_left_eq box23832_13_gram3_right_eq box23832_13_gram4_checked box23832_13_gram5_checked

private def box23832_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_13_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_13_gram14_run0 : Option (Grid 12) := box23832_13_gram14_run0Rows.map Grid.ofRows
private theorem box23832_13_gram14_run0_eq : (box23832_13_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_13_gram14_run0 := by decide +kernel

private theorem box23832_13_gram14_run : box23832_13_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_13_gram14_run0 :=
  box23832_13_gram14_run0_eq

def box23832_13_gram14 : Tree 12 := .close 1 0xb031
private theorem box23832_13_gram14_checked : box23832_13_gram14.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_13_gram14_run (by decide +kernel)

def box23832_13_gram2 : Tree 12 := .split 2 0x809191b3 1 11 (131295611156380) box23832_13_gram3 box23832_13_gram14
private theorem box23832_13_gram2_checked : box23832_13_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_13_gram2_run box23832_13_gram2_left_eq box23832_13_gram2_right_eq box23832_13_gram3_checked box23832_13_gram14_checked

def box23832_13_gram0 : Tree 12 := .split 18 0xb13221303210b25321532130321021532130321021303210b2852185619485b3b0932130 1 11 (104644277893714) box23832_13_gram1 box23832_13_gram2
private theorem box23832_13_gram0_checked : box23832_13_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_13_start = true :=
  Tree.checkToFrom_split_eq box23832_13_gram0_run box23832_13_gram0_left_eq box23832_13_gram0_right_eq box23832_13_gram1_checked box23832_13_gram2_checked

def box23832_13 : CoherenceTree 12 := .box box23832_13_gram0

theorem box23832_13_checked : box23832_13.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23832_13_gram0)
    box23832_13_start_eq box23832_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
