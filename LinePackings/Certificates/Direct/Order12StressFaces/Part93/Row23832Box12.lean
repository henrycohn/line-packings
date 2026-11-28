module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23832_12_start : Option (Grid 12) := box23832_12_startRows.map Grid.ofRows
private theorem box23832_12_start_eq : (some (angleStart row23832Pattern row23832Cuts (208959985835573, 209329421742506))) = box23832_12_start := by decide +kernel

private def box23832_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_start.bind (run row23832Orientation.signs 23 0x2153b13221303210b253215321303210215321303210b2959283215321303210a8972185619495b385b3b0939583))).map Grid.toRows)
private def box23832_12_gram0_run0 : Option (Grid 12) := box23832_12_gram0_run0Rows.map Grid.ofRows
private theorem box23832_12_gram0_run0_eq : (box23832_12_start.bind (run row23832Orientation.signs 23 0x2153b13221303210b253215321303210215321303210b2959283215321303210a8972185619495b385b3b0939583)) = box23832_12_gram0_run0 := by decide +kernel

private theorem box23832_12_gram0_run : box23832_12_start.bind (run row23832Orientation.signs 23 0x2153b13221303210b253215321303210215321303210b2959283215321303210a8972185619495b385b3b0939583) = box23832_12_gram0_run0 :=
  box23832_12_gram0_run0_eq

private def box23832_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram0_run0 0 0 1 11 (107045242469692) false).map Grid.toRows)
private def box23832_12_gram0_left : Option (Grid 12) := box23832_12_gram0_leftRows.map Grid.ofRows
private theorem box23832_12_gram0_left_eq : splitChild? row23832Orientation.signs box23832_12_gram0_run0 0 0 1 11 (107045242469692) false = box23832_12_gram0_left := by decide +kernel

private def box23832_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram0_run0 0 0 1 11 (107045242469692) true).map Grid.toRows)
private def box23832_12_gram0_right : Option (Grid 12) := box23832_12_gram0_rightRows.map Grid.ofRows
private theorem box23832_12_gram0_right_eq : splitChild? row23832Orientation.signs box23832_12_gram0_run0 0 0 1 11 (107045242469692) true = box23832_12_gram0_right := by decide +kernel

private def box23832_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210))).map Grid.toRows)
private def box23832_12_gram1_run0 : Option (Grid 12) := box23832_12_gram1_run0Rows.map Grid.ofRows
private theorem box23832_12_gram1_run0_eq : (box23832_12_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210)) = box23832_12_gram1_run0 := by decide +kernel

private theorem box23832_12_gram1_run : box23832_12_gram0_left.bind (run row23832Orientation.signs 7 0x10b3b052b231b031502121303210) = box23832_12_gram1_run0 :=
  box23832_12_gram1_run0_eq

def box23832_12_gram1 : Tree 12 := .close 7 0x10b3b052b231b031502121303210
private theorem box23832_12_gram1_checked : box23832_12_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_12_gram1_run (by decide +kernel)

private def box23832_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5))).map Grid.toRows)
private def box23832_12_gram2_run0 : Option (Grid 12) := box23832_12_gram2_run0Rows.map Grid.ofRows
private theorem box23832_12_gram2_run0_eq : (box23832_12_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5)) = box23832_12_gram2_run0 := by decide +kernel

private theorem box23832_12_gram2_run : box23832_12_gram0_right.bind (run row23832Orientation.signs 2 0x809191b5) = box23832_12_gram2_run0 :=
  box23832_12_gram2_run0_eq

private def box23832_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram2_run0 0 0 1 11 (133198999915575) false).map Grid.toRows)
private def box23832_12_gram2_left : Option (Grid 12) := box23832_12_gram2_leftRows.map Grid.ofRows
private theorem box23832_12_gram2_left_eq : splitChild? row23832Orientation.signs box23832_12_gram2_run0 0 0 1 11 (133198999915575) false = box23832_12_gram2_left := by decide +kernel

private def box23832_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram2_run0 0 0 1 11 (133198999915575) true).map Grid.toRows)
private def box23832_12_gram2_right : Option (Grid 12) := box23832_12_gram2_rightRows.map Grid.ofRows
private theorem box23832_12_gram2_right_eq : splitChild? row23832Orientation.signs box23832_12_gram2_run0 0 0 1 11 (133198999915575) true = box23832_12_gram2_right := by decide +kernel

private def box23832_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram2_left.bind (run row23832Orientation.signs 5 0x21b5b2532130321021b5))).map Grid.toRows)
private def box23832_12_gram3_run0 : Option (Grid 12) := box23832_12_gram3_run0Rows.map Grid.ofRows
private theorem box23832_12_gram3_run0_eq : (box23832_12_gram2_left.bind (run row23832Orientation.signs 5 0x21b5b2532130321021b5)) = box23832_12_gram3_run0 := by decide +kernel

private theorem box23832_12_gram3_run : box23832_12_gram2_left.bind (run row23832Orientation.signs 5 0x21b5b2532130321021b5) = box23832_12_gram3_run0 :=
  box23832_12_gram3_run0_eq

private def box23832_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram3_run0 0 0 1 11 (120122121192633) false).map Grid.toRows)
private def box23832_12_gram3_left : Option (Grid 12) := box23832_12_gram3_leftRows.map Grid.ofRows
private theorem box23832_12_gram3_left_eq : splitChild? row23832Orientation.signs box23832_12_gram3_run0 0 0 1 11 (120122121192633) false = box23832_12_gram3_left := by decide +kernel

private def box23832_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram3_run0 0 0 1 11 (120122121192633) true).map Grid.toRows)
private def box23832_12_gram3_right : Option (Grid 12) := box23832_12_gram3_rightRows.map Grid.ofRows
private theorem box23832_12_gram3_right_eq : splitChild? row23832Orientation.signs box23832_12_gram3_run0 0 0 1 11 (120122121192633) true = box23832_12_gram3_right := by decide +kernel

private def box23832_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram3_left.bind (run row23832Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210))).map Grid.toRows)
private def box23832_12_gram4_run0 : Option (Grid 12) := box23832_12_gram4_run0Rows.map Grid.ofRows
private theorem box23832_12_gram4_run0_eq : (box23832_12_gram3_left.bind (run row23832Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210)) = box23832_12_gram4_run0 := by decide +kernel

private theorem box23832_12_gram4_run : box23832_12_gram3_left.bind (run row23832Orientation.signs 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210) = box23832_12_gram4_run0 :=
  box23832_12_gram4_run0_eq

def box23832_12_gram4 : Tree 12 := .close 14 0xb152b251b2312130321021b5b2312130321021b5b25353b121303210
private theorem box23832_12_gram4_checked : box23832_12_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_12_gram4_run (by decide +kernel)

private def box23832_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram3_right.bind (run row23832Orientation.signs 1 0x5021))).map Grid.toRows)
private def box23832_12_gram5_run0 : Option (Grid 12) := box23832_12_gram5_run0Rows.map Grid.ofRows
private theorem box23832_12_gram5_run0_eq : (box23832_12_gram3_right.bind (run row23832Orientation.signs 1 0x5021)) = box23832_12_gram5_run0 := by decide +kernel

private theorem box23832_12_gram5_run : box23832_12_gram3_right.bind (run row23832Orientation.signs 1 0x5021) = box23832_12_gram5_run0 :=
  box23832_12_gram5_run0_eq

private def box23832_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram5_run0 0 0 1 11 (126660560554104) false).map Grid.toRows)
private def box23832_12_gram5_left : Option (Grid 12) := box23832_12_gram5_leftRows.map Grid.ofRows
private theorem box23832_12_gram5_left_eq : splitChild? row23832Orientation.signs box23832_12_gram5_run0 0 0 1 11 (126660560554104) false = box23832_12_gram5_left := by decide +kernel

private def box23832_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram5_run0 0 0 1 11 (126660560554104) true).map Grid.toRows)
private def box23832_12_gram5_right : Option (Grid 12) := box23832_12_gram5_rightRows.map Grid.ofRows
private theorem box23832_12_gram5_right_eq : splitChild? row23832Orientation.signs box23832_12_gram5_run0 0 0 1 11 (126660560554104) true = box23832_12_gram5_right := by decide +kernel

private def box23832_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram5_left.bind (run row23832Orientation.signs 28 0x2130321021b57385a39485b394b3b2534253a243a3724351a54142538451534121303210a29721b57385a394a194b25354b153b143b1b051))).map Grid.toRows)
private def box23832_12_gram6_run0 : Option (Grid 12) := box23832_12_gram6_run0Rows.map Grid.ofRows
private theorem box23832_12_gram6_run0_eq : (box23832_12_gram5_left.bind (run row23832Orientation.signs 28 0x2130321021b57385a39485b394b3b2534253a243a3724351a54142538451534121303210a29721b57385a394a194b25354b153b143b1b051)) = box23832_12_gram6_run0 := by decide +kernel

private theorem box23832_12_gram6_run : box23832_12_gram5_left.bind (run row23832Orientation.signs 28 0x2130321021b57385a39485b394b3b2534253a243a3724351a54142538451534121303210a29721b57385a394a194b25354b153b143b1b051) = box23832_12_gram6_run0 :=
  box23832_12_gram6_run0_eq

private def box23832_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram6_run0 0 0 1 11 (123391340873368) false).map Grid.toRows)
private def box23832_12_gram6_left : Option (Grid 12) := box23832_12_gram6_leftRows.map Grid.ofRows
private theorem box23832_12_gram6_left_eq : splitChild? row23832Orientation.signs box23832_12_gram6_run0 0 0 1 11 (123391340873368) false = box23832_12_gram6_left := by decide +kernel

private def box23832_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_12_gram6_run0 0 0 1 11 (123391340873368) true).map Grid.toRows)
private def box23832_12_gram6_right : Option (Grid 12) := box23832_12_gram6_rightRows.map Grid.ofRows
private theorem box23832_12_gram6_right_eq : splitChild? row23832Orientation.signs box23832_12_gram6_run0 0 0 1 11 (123391340873368) true = box23832_12_gram6_right := by decide +kernel

private def box23832_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram6_left.bind (run row23832Orientation.signs 32 0x86a4a864869161b0b6906490b64064a8a875a58494b384b391b381b360b2753243b1a891b2514051b690649081302130321043b591b521b5738595b385b390b380b3b25354b153b150b1b031))).map Grid.toRows)
private def box23832_12_gram7_run0 : Option (Grid 12) := box23832_12_gram7_run0Rows.map Grid.ofRows
private theorem box23832_12_gram7_run0_eq : (box23832_12_gram6_left.bind (run row23832Orientation.signs 32 0x86a4a864869161b0b6906490b64064a8a875a58494b384b391b381b360b2753243b1a891b2514051b690649081302130321043b591b521b5738595b385b390b380b3b25354b153b150b1b031)) = box23832_12_gram7_run0 := by decide +kernel

private def box23832_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram7_run0.bind (run row23832Orientation.signs 6 0x86a4a864869161b0b6906490))).map Grid.toRows)
private def box23832_12_gram7_run32 : Option (Grid 12) := box23832_12_gram7_run32Rows.map Grid.ofRows
private theorem box23832_12_gram7_run32_eq : (box23832_12_gram7_run0.bind (run row23832Orientation.signs 6 0x86a4a864869161b0b6906490)) = box23832_12_gram7_run32 := by decide +kernel

private theorem box23832_12_gram7_run : box23832_12_gram6_left.bind (run row23832Orientation.signs 38 0x86a4a864869161b0b6906490b64064a8a875a58494b384b391b381b360b2753243b1a891b2514051b690649081302130321043b591b521b5738595b385b390b380b3b25354b153b150b1b031) = box23832_12_gram7_run32 :=
  run_from_eq row23832Orientation.signs 32 6 0x86a4a864869161b0b6906490b64064a8a875a58494b384b391b381b360b2753243b1a891b2514051b690649081302130321043b591b521b5738595b385b390b380b3b25354b153b150b1b031 box23832_12_gram7_run0_eq (box23832_12_gram7_run32_eq)

def box23832_12_gram7 : Tree 12 := .close 38 0x86a4a864869161b0b6906490b64064a8a875a58494b384b391b381b360b2753243b1a891b2514051b690649081302130321043b591b521b5738595b385b390b380b3b25354b153b150b1b031
private theorem box23832_12_gram7_checked : box23832_12_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box23832_12_gram7_run (by decide +kernel)

private def box23832_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram6_right.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083b2534253a543a243a372a89143514051321021b57385a375a1b4a194a58485b394b384b391b381b380b3b2534253a543a243a37254b153b143b150b1b051b031))).map Grid.toRows)
private def box23832_12_gram8_run0 : Option (Grid 12) := box23832_12_gram8_run0Rows.map Grid.ofRows
private theorem box23832_12_gram8_run0_eq : (box23832_12_gram6_right.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083b2534253a543a243a372a89143514051321021b57385a375a1b4a194a58485b394b384b391b381b380b3b2534253a543a243a37254b153b143b150b1b051b031)) = box23832_12_gram8_run0 := by decide +kernel

private def box23832_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram8_run0.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083))).map Grid.toRows)
private def box23832_12_gram8_run32 : Option (Grid 12) := box23832_12_gram8_run32Rows.map Grid.ofRows
private theorem box23832_12_gram8_run32_eq : (box23832_12_gram8_run0.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083)) = box23832_12_gram8_run32 := by decide +kernel

private def box23832_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram8_run32.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091))).map Grid.toRows)
private def box23832_12_gram8_run64 : Option (Grid 12) := box23832_12_gram8_run64Rows.map Grid.ofRows
private theorem box23832_12_gram8_run64_eq : (box23832_12_gram8_run32.bind (run row23832Orientation.signs 32 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091)) = box23832_12_gram8_run64 := by decide +kernel

private def box23832_12_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram8_run64.bind (run row23832Orientation.signs 23 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2))).map Grid.toRows)
private def box23832_12_gram8_run96 : Option (Grid 12) := box23832_12_gram8_run96Rows.map Grid.ofRows
private theorem box23832_12_gram8_run96_eq : (box23832_12_gram8_run64.bind (run row23832Orientation.signs 23 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2)) = box23832_12_gram8_run96 := by decide +kernel

private theorem box23832_12_gram8_run : box23832_12_gram6_right.bind (run row23832Orientation.signs 119 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083b2534253a543a243a372a89143514051321021b57385a375a1b4a194a58485b394b384b391b381b380b3b2534253a543a243a37254b153b143b150b1b051b031) = box23832_12_gram8_run96 :=
  run_from_eq row23832Orientation.signs 32 87 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083b2534253a543a243a372a89143514051321021b57385a375a1b4a194a58485b394b384b391b381b380b3b2534253a543a243a37254b153b143b150b1b051b031 box23832_12_gram8_run0_eq (run_from_eq row23832Orientation.signs 32 55 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083 box23832_12_gram8_run32_eq (run_from_eq row23832Orientation.signs 32 23 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091 box23832_12_gram8_run64_eq (box23832_12_gram8_run96_eq)))

def box23832_12_gram8 : Tree 12 := .close 119 0x76a474627691978164a064907190619074a971a970a9a9b861a8a097a186a875a1b46194a094a5844253a54360b2a891b6a064a0b69064906190ba60a960ba40a3b8a186a1b4a394a09460b2b6906190ba60a960ba40a04360b2a072a091b690a960a375a584a24360b2a0b1a091b690ba403240a9b8a186a385a875a584b25342533240a8757094a5844253a54360b2a372a072b6907490719061903240a375ba94a8947094a58494b384b39083b2534253a543a243a372a89143514051321021b57385a375a1b4a194a58485b394b384b391b381b380b3b2534253a543a243a37254b153b143b150b1b051b031
private theorem box23832_12_gram8_checked : box23832_12_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box23832_12_gram8_run (by decide +kernel)

def box23832_12_gram6 : Tree 12 := .split 28 0x2130321021b57385a39485b394b3b2534253a243a3724351a54142538451534121303210a29721b57385a394a194b25354b153b143b1b051 1 11 (123391340873368) box23832_12_gram7 box23832_12_gram8
private theorem box23832_12_gram6_checked : box23832_12_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box23832_12_gram6_run box23832_12_gram6_left_eq box23832_12_gram6_right_eq box23832_12_gram7_checked box23832_12_gram8_checked

private def box23832_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram5_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_12_gram9_run0 : Option (Grid 12) := box23832_12_gram9_run0Rows.map Grid.ofRows
private theorem box23832_12_gram9_run0_eq : (box23832_12_gram5_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_12_gram9_run0 := by decide +kernel

private theorem box23832_12_gram9_run : box23832_12_gram5_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_12_gram9_run0 :=
  box23832_12_gram9_run0_eq

def box23832_12_gram9 : Tree 12 := .close 1 0xb031
private theorem box23832_12_gram9_checked : box23832_12_gram9.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_12_gram9_run (by decide +kernel)

def box23832_12_gram5 : Tree 12 := .split 1 0x5021 1 11 (126660560554104) box23832_12_gram6 box23832_12_gram9
private theorem box23832_12_gram5_checked : box23832_12_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_12_gram5_run box23832_12_gram5_left_eq box23832_12_gram5_right_eq box23832_12_gram6_checked box23832_12_gram9_checked

def box23832_12_gram3 : Tree 12 := .split 5 0x21b5b2532130321021b5 1 11 (120122121192633) box23832_12_gram4 box23832_12_gram5
private theorem box23832_12_gram3_checked : box23832_12_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_12_gram3_run box23832_12_gram3_left_eq box23832_12_gram3_right_eq box23832_12_gram4_checked box23832_12_gram5_checked

private def box23832_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_12_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_12_gram10_run0 : Option (Grid 12) := box23832_12_gram10_run0Rows.map Grid.ofRows
private theorem box23832_12_gram10_run0_eq : (box23832_12_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_12_gram10_run0 := by decide +kernel

private theorem box23832_12_gram10_run : box23832_12_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_12_gram10_run0 :=
  box23832_12_gram10_run0_eq

def box23832_12_gram10 : Tree 12 := .close 1 0xb031
private theorem box23832_12_gram10_checked : box23832_12_gram10.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_12_gram10_run (by decide +kernel)

def box23832_12_gram2 : Tree 12 := .split 2 0x809191b5 1 11 (133198999915575) box23832_12_gram3 box23832_12_gram10
private theorem box23832_12_gram2_checked : box23832_12_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_12_gram2_run box23832_12_gram2_left_eq box23832_12_gram2_right_eq box23832_12_gram3_checked box23832_12_gram10_checked

def box23832_12_gram0 : Tree 12 := .split 23 0x2153b13221303210b253215321303210215321303210b2959283215321303210a8972185619495b385b3b0939583 1 11 (107045242469692) box23832_12_gram1 box23832_12_gram2
private theorem box23832_12_gram0_checked : box23832_12_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_12_start = true :=
  Tree.checkToFrom_split_eq box23832_12_gram0_run box23832_12_gram0_left_eq box23832_12_gram0_right_eq box23832_12_gram1_checked box23832_12_gram2_checked

def box23832_12 : CoherenceTree 12 := .box box23832_12_gram0

theorem box23832_12_checked : box23832_12.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23832_12_gram0)
    box23832_12_start_eq box23832_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
