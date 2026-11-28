module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23832_11_start : Option (Grid 12) := box23832_11_startRows.map Grid.ofRows
private theorem box23832_11_start_eq : (some (angleStart row23832Pattern row23832Cuts (208590549928640, 208959985835573))) = box23832_11_start := by decide +kernel

private def box23832_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_start.bind (run row23832Orientation.signs 22 0xb13221303210b253215321303210215321303210b2952153213032102185619495b3b0939583928321303210))).map Grid.toRows)
private def box23832_11_gram0_run0 : Option (Grid 12) := box23832_11_gram0_run0Rows.map Grid.ofRows
private theorem box23832_11_gram0_run0_eq : (box23832_11_start.bind (run row23832Orientation.signs 22 0xb13221303210b253215321303210215321303210b2952153213032102185619495b3b0939583928321303210)) = box23832_11_gram0_run0 := by decide +kernel

private theorem box23832_11_gram0_run : box23832_11_start.bind (run row23832Orientation.signs 22 0xb13221303210b253215321303210215321303210b2952153213032102185619495b3b0939583928321303210) = box23832_11_gram0_run0 :=
  box23832_11_gram0_run0_eq

private def box23832_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram0_run0 0 0 1 11 (109396113926857) false).map Grid.toRows)
private def box23832_11_gram0_left : Option (Grid 12) := box23832_11_gram0_leftRows.map Grid.ofRows
private theorem box23832_11_gram0_left_eq : splitChild? row23832Orientation.signs box23832_11_gram0_run0 0 0 1 11 (109396113926857) false = box23832_11_gram0_left := by decide +kernel

private def box23832_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram0_run0 0 0 1 11 (109396113926857) true).map Grid.toRows)
private def box23832_11_gram0_right : Option (Grid 12) := box23832_11_gram0_rightRows.map Grid.ofRows
private theorem box23832_11_gram0_right_eq : splitChild? row23832Orientation.signs box23832_11_gram0_run0 0 0 1 11 (109396113926857) true = box23832_11_gram0_right := by decide +kernel

private def box23832_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram0_left.bind (run row23832Orientation.signs 4 0x10b3b051b0315021))).map Grid.toRows)
private def box23832_11_gram1_run0 : Option (Grid 12) := box23832_11_gram1_run0Rows.map Grid.ofRows
private theorem box23832_11_gram1_run0_eq : (box23832_11_gram0_left.bind (run row23832Orientation.signs 4 0x10b3b051b0315021)) = box23832_11_gram1_run0 := by decide +kernel

private theorem box23832_11_gram1_run : box23832_11_gram0_left.bind (run row23832Orientation.signs 4 0x10b3b051b0315021) = box23832_11_gram1_run0 :=
  box23832_11_gram1_run0_eq

def box23832_11_gram1 : Tree 12 := .close 4 0x10b3b051b0315021
private theorem box23832_11_gram1_checked : box23832_11_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_11_gram1_run (by decide +kernel)

private def box23832_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5))).map Grid.toRows)
private def box23832_11_gram2_run0 : Option (Grid 12) := box23832_11_gram2_run0Rows.map Grid.ofRows
private theorem box23832_11_gram2_run0_eq : (box23832_11_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5)) = box23832_11_gram2_run0 := by decide +kernel

private theorem box23832_11_gram2_run : box23832_11_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5) = box23832_11_gram2_run0 :=
  box23832_11_gram2_run0_eq

private def box23832_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram2_run0 0 0 1 11 (135073477817710) false).map Grid.toRows)
private def box23832_11_gram2_left : Option (Grid 12) := box23832_11_gram2_leftRows.map Grid.ofRows
private theorem box23832_11_gram2_left_eq : splitChild? row23832Orientation.signs box23832_11_gram2_run0 0 0 1 11 (135073477817710) false = box23832_11_gram2_left := by decide +kernel

private def box23832_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram2_run0 0 0 1 11 (135073477817710) true).map Grid.toRows)
private def box23832_11_gram2_right : Option (Grid 12) := box23832_11_gram2_rightRows.map Grid.ofRows
private theorem box23832_11_gram2_right_eq : splitChild? row23832Orientation.signs box23832_11_gram2_run0 0 0 1 11 (135073477817710) true = box23832_11_gram2_right := by decide +kernel

private def box23832_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram2_left.bind (run row23832Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box23832_11_gram3_run0 : Option (Grid 12) := box23832_11_gram3_run0Rows.map Grid.ofRows
private theorem box23832_11_gram3_run0_eq : (box23832_11_gram2_left.bind (run row23832Orientation.signs 1 0x21b5)) = box23832_11_gram3_run0 := by decide +kernel

private theorem box23832_11_gram3_run : box23832_11_gram2_left.bind (run row23832Orientation.signs 1 0x21b5) = box23832_11_gram3_run0 :=
  box23832_11_gram3_run0_eq

private def box23832_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram3_run0 0 0 1 11 (122234795872283) false).map Grid.toRows)
private def box23832_11_gram3_left : Option (Grid 12) := box23832_11_gram3_leftRows.map Grid.ofRows
private theorem box23832_11_gram3_left_eq : splitChild? row23832Orientation.signs box23832_11_gram3_run0 0 0 1 11 (122234795872283) false = box23832_11_gram3_left := by decide +kernel

private def box23832_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram3_run0 0 0 1 11 (122234795872283) true).map Grid.toRows)
private def box23832_11_gram3_right : Option (Grid 12) := box23832_11_gram3_rightRows.map Grid.ofRows
private theorem box23832_11_gram3_right_eq : splitChild? row23832Orientation.signs box23832_11_gram3_run0 0 0 1 11 (122234795872283) true = box23832_11_gram3_right := by decide +kernel

private def box23832_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram3_left.bind (run row23832Orientation.signs 32 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b043b0b6909130813021303210a28621b57385a394a19482b390b380b342514051b231b0315031b02150212130321043b521b585b3b25354b153b1b05121303210))).map Grid.toRows)
private def box23832_11_gram4_run0 : Option (Grid 12) := box23832_11_gram4_run0Rows.map Grid.ofRows
private theorem box23832_11_gram4_run0_eq : (box23832_11_gram3_left.bind (run row23832Orientation.signs 32 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b043b0b6909130813021303210a28621b57385a394a19482b390b380b342514051b231b0315031b02150212130321043b521b585b3b25354b153b1b05121303210)) = box23832_11_gram4_run0 := by decide +kernel

private def box23832_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram4_run0.bind (run row23832Orientation.signs 32 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b0))).map Grid.toRows)
private def box23832_11_gram4_run32 : Option (Grid 12) := box23832_11_gram4_run32Rows.map Grid.ofRows
private theorem box23832_11_gram4_run32_eq : (box23832_11_gram4_run0.bind (run row23832Orientation.signs 32 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b0)) = box23832_11_gram4_run32 := by decide +kernel

private def box23832_11_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram4_run32.bind (run row23832Orientation.signs 15 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541))).map Grid.toRows)
private def box23832_11_gram4_run64 : Option (Grid 12) := box23832_11_gram4_run64Rows.map Grid.ofRows
private theorem box23832_11_gram4_run64_eq : (box23832_11_gram4_run32.bind (run row23832Orientation.signs 15 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541)) = box23832_11_gram4_run64 := by decide +kernel

private theorem box23832_11_gram4_run : box23832_11_gram3_left.bind (run row23832Orientation.signs 79 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b043b0b6909130813021303210a28621b57385a394a19482b390b380b342514051b231b0315031b02150212130321043b521b585b3b25354b153b1b05121303210) = box23832_11_gram4_run64 :=
  run_from_eq row23832Orientation.signs 32 47 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b043b0b6909130813021303210a28621b57385a394a19482b390b380b342514051b231b0315031b02150212130321043b521b585b3b25354b153b1b05121303210 box23832_11_gram4_run0_eq (run_from_eq row23832Orientation.signs 32 15 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b0 box23832_11_gram4_run32_eq (box23832_11_gram4_run64_eq))

def box23832_11_gram4 : Tree 12 := .close 79 0xa186a875a1b4a58485b384b343b261b2ba62a562753286918491b2516541b2314231532164b0b69061902130321073b821b5a875a894a58484b391b381b39083a24365b261b260b2a372b73243b1a8918491b2514251a541b231423194b043b0b6909130813021303210a28621b57385a394a19482b390b380b342514051b231b0315031b02150212130321043b521b585b3b25354b153b1b05121303210
private theorem box23832_11_gram4_checked : box23832_11_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_11_gram4_run (by decide +kernel)

private def box23832_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram3_right.bind (run row23832Orientation.signs 3 0x849191b35021))).map Grid.toRows)
private def box23832_11_gram5_run0 : Option (Grid 12) := box23832_11_gram5_run0Rows.map Grid.ofRows
private theorem box23832_11_gram5_run0_eq : (box23832_11_gram3_right.bind (run row23832Orientation.signs 3 0x849191b35021)) = box23832_11_gram5_run0 := by decide +kernel

private theorem box23832_11_gram5_run : box23832_11_gram3_right.bind (run row23832Orientation.signs 3 0x849191b35021) = box23832_11_gram5_run0 :=
  box23832_11_gram5_run0_eq

private def box23832_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram5_run0 0 0 1 11 (128654136844996) false).map Grid.toRows)
private def box23832_11_gram5_left : Option (Grid 12) := box23832_11_gram5_leftRows.map Grid.ofRows
private theorem box23832_11_gram5_left_eq : splitChild? row23832Orientation.signs box23832_11_gram5_run0 0 0 1 11 (128654136844996) false = box23832_11_gram5_left := by decide +kernel

private def box23832_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram5_run0 0 0 1 11 (128654136844996) true).map Grid.toRows)
private def box23832_11_gram5_right : Option (Grid 12) := box23832_11_gram5_rightRows.map Grid.ofRows
private theorem box23832_11_gram5_right_eq : splitChild? row23832Orientation.signs box23832_11_gram5_run0 0 0 1 11 (128654136844996) true = box23832_11_gram5_right := by decide +kernel

private def box23832_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram5_left.bind (run row23832Orientation.signs 24 0x3210b2535341b6902130321021b5a3949083b25343514051a5412130321021b580b3b25354b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_11_gram6_run0 : Option (Grid 12) := box23832_11_gram6_run0Rows.map Grid.ofRows
private theorem box23832_11_gram6_run0_eq : (box23832_11_gram5_left.bind (run row23832Orientation.signs 24 0x3210b2535341b6902130321021b5a3949083b25343514051a5412130321021b580b3b25354b153b143b150b1b051b031)) = box23832_11_gram6_run0 := by decide +kernel

private theorem box23832_11_gram6_run : box23832_11_gram5_left.bind (run row23832Orientation.signs 24 0x3210b2535341b6902130321021b5a3949083b25343514051a5412130321021b580b3b25354b153b143b150b1b051b031) = box23832_11_gram6_run0 :=
  box23832_11_gram6_run0_eq

private def box23832_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram6_run0 0 0 1 11 (125444466358639) false).map Grid.toRows)
private def box23832_11_gram6_left : Option (Grid 12) := box23832_11_gram6_leftRows.map Grid.ofRows
private theorem box23832_11_gram6_left_eq : splitChild? row23832Orientation.signs box23832_11_gram6_run0 0 0 1 11 (125444466358639) false = box23832_11_gram6_left := by decide +kernel

private def box23832_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_11_gram6_run0 0 0 1 11 (125444466358639) true).map Grid.toRows)
private def box23832_11_gram6_right : Option (Grid 12) := box23832_11_gram6_rightRows.map Grid.ofRows
private theorem box23832_11_gram6_right_eq : splitChild? row23832Orientation.signs box23832_11_gram6_run0 0 0 1 11 (125444466358639) true = box23832_11_gram6_right := by decide +kernel

private def box23832_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram6_left.bind (run row23832Orientation.signs 32 0xa296a985a875a584a28492b382b3b253425375323210a5867385a875a58484b36592753243b1a8914351954121309210321091b521b57385a19495b385b394b392b381b3b25354b153b1))).map Grid.toRows)
private def box23832_11_gram7_run0 : Option (Grid 12) := box23832_11_gram7_run0Rows.map Grid.ofRows
private theorem box23832_11_gram7_run0_eq : (box23832_11_gram6_left.bind (run row23832Orientation.signs 32 0xa296a985a875a584a28492b382b3b253425375323210a5867385a875a58484b36592753243b1a8914351954121309210321091b521b57385a19495b385b394b392b381b3b25354b153b1)) = box23832_11_gram7_run0 := by decide +kernel

private def box23832_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram7_run0.bind (run row23832Orientation.signs 5 0xa296a985a875a584a284))).map Grid.toRows)
private def box23832_11_gram7_run32 : Option (Grid 12) := box23832_11_gram7_run32Rows.map Grid.ofRows
private theorem box23832_11_gram7_run32_eq : (box23832_11_gram7_run0.bind (run row23832Orientation.signs 5 0xa296a985a875a584a284)) = box23832_11_gram7_run32 := by decide +kernel

private theorem box23832_11_gram7_run : box23832_11_gram6_left.bind (run row23832Orientation.signs 37 0xa296a985a875a584a28492b382b3b253425375323210a5867385a875a58484b36592753243b1a8914351954121309210321091b521b57385a19495b385b394b392b381b3b25354b153b1) = box23832_11_gram7_run32 :=
  run_from_eq row23832Orientation.signs 32 5 0xa296a985a875a584a28492b382b3b253425375323210a5867385a875a58484b36592753243b1a8914351954121309210321091b521b57385a19495b385b394b392b381b3b25354b153b1 box23832_11_gram7_run0_eq (box23832_11_gram7_run32_eq)

def box23832_11_gram7 : Tree 12 := .close 37 0xa296a985a875a584a28492b382b3b253425375323210a5867385a875a58484b36592753243b1a8914351954121309210321091b521b57385a19495b385b394b392b381b3b25354b153b1
private theorem box23832_11_gram7_checked : box23832_11_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box23832_11_gram7_run (by decide +kernel)

private def box23832_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram6_right.bind (run row23832Orientation.signs 32 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083b2534253a543a24360b2a372a89143514051b69061903240a0867385a1b4a194709485b394b391b381b390b380b3b253425360b254b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_11_gram8_run0 : Option (Grid 12) := box23832_11_gram8_run0Rows.map Grid.ofRows
private theorem box23832_11_gram8_run0_eq : (box23832_11_gram6_right.bind (run row23832Orientation.signs 32 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083b2534253a543a24360b2a372a89143514051b69061903240a0867385a1b4a194709485b394b391b381b390b380b3b253425360b254b153b143b150b1b051b031)) = box23832_11_gram8_run0 := by decide +kernel

private def box23832_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram8_run0.bind (run row23832Orientation.signs 32 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083))).map Grid.toRows)
private def box23832_11_gram8_run32 : Option (Grid 12) := box23832_11_gram8_run32Rows.map Grid.ofRows
private theorem box23832_11_gram8_run32_eq : (box23832_11_gram8_run0.bind (run row23832Orientation.signs 32 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083)) = box23832_11_gram8_run32 := by decide +kernel

private def box23832_11_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram8_run32.bind (run row23832Orientation.signs 8 0x90646052654164a0649065a8a586a086))).map Grid.toRows)
private def box23832_11_gram8_run64 : Option (Grid 12) := box23832_11_gram8_run64Rows.map Grid.ofRows
private theorem box23832_11_gram8_run64_eq : (box23832_11_gram8_run32.bind (run row23832Orientation.signs 8 0x90646052654164a0649065a8a586a086)) = box23832_11_gram8_run64 := by decide +kernel

private theorem box23832_11_gram8_run : box23832_11_gram6_right.bind (run row23832Orientation.signs 72 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083b2534253a543a24360b2a372a89143514051b69061903240a0867385a1b4a194709485b394b391b381b390b380b3b253425360b254b153b143b150b1b051b031) = box23832_11_gram8_run64 :=
  run_from_eq row23832Orientation.signs 32 40 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083b2534253a543a24360b2a372a89143514051b69061903240a0867385a1b4a194709485b394b391b381b390b380b3b253425360b254b153b143b150b1b051b031 box23832_11_gram8_run0_eq (run_from_eq row23832Orientation.signs 32 8 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083 box23832_11_gram8_run32_eq (box23832_11_gram8_run64_eq))

def box23832_11_gram8 : Tree 12 := .close 72 0x90646052654164a0649065a8a586a086a87561a460a4a094a072a541654164906190a96065a8a186a875a584a28482b3b253425360b2a072a091b69061903240a9b8a186a875a894a58494b384b39083b2534253a543a24360b2a372a89143514051b69061903240a0867385a1b4a194709485b394b391b381b390b380b3b253425360b254b153b143b150b1b051b031
private theorem box23832_11_gram8_checked : box23832_11_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box23832_11_gram8_run (by decide +kernel)

def box23832_11_gram6 : Tree 12 := .split 24 0x3210b2535341b6902130321021b5a3949083b25343514051a5412130321021b580b3b25354b153b143b150b1b051b031 1 11 (125444466358639) box23832_11_gram7 box23832_11_gram8
private theorem box23832_11_gram6_checked : box23832_11_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box23832_11_gram6_run box23832_11_gram6_left_eq box23832_11_gram6_right_eq box23832_11_gram7_checked box23832_11_gram8_checked

private def box23832_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram5_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_11_gram9_run0 : Option (Grid 12) := box23832_11_gram9_run0Rows.map Grid.ofRows
private theorem box23832_11_gram9_run0_eq : (box23832_11_gram5_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_11_gram9_run0 := by decide +kernel

private theorem box23832_11_gram9_run : box23832_11_gram5_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_11_gram9_run0 :=
  box23832_11_gram9_run0_eq

def box23832_11_gram9 : Tree 12 := .close 1 0xb031
private theorem box23832_11_gram9_checked : box23832_11_gram9.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_11_gram9_run (by decide +kernel)

def box23832_11_gram5 : Tree 12 := .split 3 0x849191b35021 1 11 (128654136844996) box23832_11_gram6 box23832_11_gram9
private theorem box23832_11_gram5_checked : box23832_11_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_11_gram5_run box23832_11_gram5_left_eq box23832_11_gram5_right_eq box23832_11_gram6_checked box23832_11_gram9_checked

def box23832_11_gram3 : Tree 12 := .split 1 0x21b5 1 11 (122234795872283) box23832_11_gram4 box23832_11_gram5
private theorem box23832_11_gram3_checked : box23832_11_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_11_gram3_run box23832_11_gram3_left_eq box23832_11_gram3_right_eq box23832_11_gram4_checked box23832_11_gram5_checked

private def box23832_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_11_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_11_gram10_run0 : Option (Grid 12) := box23832_11_gram10_run0Rows.map Grid.ofRows
private theorem box23832_11_gram10_run0_eq : (box23832_11_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_11_gram10_run0 := by decide +kernel

private theorem box23832_11_gram10_run : box23832_11_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_11_gram10_run0 :=
  box23832_11_gram10_run0_eq

def box23832_11_gram10 : Tree 12 := .close 1 0xb031
private theorem box23832_11_gram10_checked : box23832_11_gram10.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_11_gram10_run (by decide +kernel)

def box23832_11_gram2 : Tree 12 := .split 2 0x809191b5 1 11 (135073477817710) box23832_11_gram3 box23832_11_gram10
private theorem box23832_11_gram2_checked : box23832_11_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_11_gram2_run box23832_11_gram2_left_eq box23832_11_gram2_right_eq box23832_11_gram3_checked box23832_11_gram10_checked

def box23832_11_gram0 : Tree 12 := .split 22 0xb13221303210b253215321303210215321303210b2952153213032102185619495b3b0939583928321303210 1 11 (109396113926857) box23832_11_gram1 box23832_11_gram2
private theorem box23832_11_gram0_checked : box23832_11_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_11_start = true :=
  Tree.checkToFrom_split_eq box23832_11_gram0_run box23832_11_gram0_left_eq box23832_11_gram0_right_eq box23832_11_gram1_checked box23832_11_gram2_checked

def box23832_11 : CoherenceTree 12 := .box box23832_11_gram0

theorem box23832_11_checked : box23832_11.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23832_11_gram0)
    box23832_11_start_eq box23832_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
