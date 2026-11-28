module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27784_14_start : Option (Grid 12) := box27784_14_startRows.map Grid.ofRows
private theorem box27784_14_start_eq : (some (angleStart row27784Pattern row27784Cuts (208959985835573, 209329421742506))) = box27784_14_start := by decide +kernel

private def box27784_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_start.bind (run row27784Orientation.signs 4 0x54a1a184a187b184))).map Grid.toRows)
private def box27784_14_gram0_run0 : Option (Grid 12) := box27784_14_gram0_run0Rows.map Grid.ofRows
private theorem box27784_14_gram0_run0_eq : (box27784_14_start.bind (run row27784Orientation.signs 4 0x54a1a184a187b184)) = box27784_14_gram0_run0 := by decide +kernel

private theorem box27784_14_gram0_run : box27784_14_start.bind (run row27784Orientation.signs 4 0x54a1a184a187b184) = box27784_14_gram0_run0 :=
  box27784_14_gram0_run0_eq

private def box27784_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram0_run0 0 0 3 4 (109083870869710) false).map Grid.toRows)
private def box27784_14_gram0_left : Option (Grid 12) := box27784_14_gram0_leftRows.map Grid.ofRows
private theorem box27784_14_gram0_left_eq : splitChild? row27784Orientation.signs box27784_14_gram0_run0 0 0 3 4 (109083870869710) false = box27784_14_gram0_left := by decide +kernel

private def box27784_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram0_run0 0 0 3 4 (109083870869710) true).map Grid.toRows)
private def box27784_14_gram0_right : Option (Grid 12) := box27784_14_gram0_rightRows.map Grid.ofRows
private theorem box27784_14_gram0_right_eq : splitChild? row27784Orientation.signs box27784_14_gram0_run0 0 0 3 4 (109083870869710) true = box27784_14_gram0_right := by decide +kernel

private def box27784_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043))).map Grid.toRows)
private def box27784_14_gram1_run0 : Option (Grid 12) := box27784_14_gram1_run0Rows.map Grid.ofRows
private theorem box27784_14_gram1_run0_eq : (box27784_14_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043)) = box27784_14_gram1_run0 := by decide +kernel

private theorem box27784_14_gram1_run : box27784_14_gram0_left.bind (run row27784Orientation.signs 4 0xa051439021305043) = box27784_14_gram1_run0 :=
  box27784_14_gram1_run0_eq

private def box27784_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram1_run0 0 0 3 4 (80476022692285) false).map Grid.toRows)
private def box27784_14_gram1_left : Option (Grid 12) := box27784_14_gram1_leftRows.map Grid.ofRows
private theorem box27784_14_gram1_left_eq : splitChild? row27784Orientation.signs box27784_14_gram1_run0 0 0 3 4 (80476022692285) false = box27784_14_gram1_left := by decide +kernel

private def box27784_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram1_run0 0 0 3 4 (80476022692285) true).map Grid.toRows)
private def box27784_14_gram1_right : Option (Grid 12) := box27784_14_gram1_rightRows.map Grid.ofRows
private theorem box27784_14_gram1_right_eq : splitChild? row27784Orientation.signs box27784_14_gram1_run0 0 0 3 4 (80476022692285) true = box27784_14_gram1_right := by decide +kernel

private def box27784_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431))).map Grid.toRows)
private def box27784_14_gram2_run0 : Option (Grid 12) := box27784_14_gram2_run0Rows.map Grid.ofRows
private theorem box27784_14_gram2_run0_eq : (box27784_14_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431)) = box27784_14_gram2_run0 := by decide +kernel

private theorem box27784_14_gram2_run : box27784_14_gram1_left.bind (run row27784Orientation.signs 7 0x40a550a4a0844093a08380435431) = box27784_14_gram2_run0 :=
  box27784_14_gram2_run0_eq

def box27784_14_gram2 : Tree 12 := .close 7 0x40a550a4a0844093a08380435431
private theorem box27784_14_gram2_checked : box27784_14_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_14_gram2_run (by decide +kernel)

private def box27784_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram1_right.bind (run row27784Orientation.signs 17 0x827154a390a321a021808270984073a471a470a4b384a384a184a084814380434031))).map Grid.toRows)
private def box27784_14_gram3_run0 : Option (Grid 12) := box27784_14_gram3_run0Rows.map Grid.ofRows
private theorem box27784_14_gram3_run0_eq : (box27784_14_gram1_right.bind (run row27784Orientation.signs 17 0x827154a390a321a021808270984073a471a470a4b384a384a184a084814380434031)) = box27784_14_gram3_run0 := by decide +kernel

private theorem box27784_14_gram3_run : box27784_14_gram1_right.bind (run row27784Orientation.signs 17 0x827154a390a321a021808270984073a471a470a4b384a384a184a084814380434031) = box27784_14_gram3_run0 :=
  box27784_14_gram3_run0_eq

private def box27784_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram3_run0 0 0 3 4 (94779946780997) false).map Grid.toRows)
private def box27784_14_gram3_left : Option (Grid 12) := box27784_14_gram3_leftRows.map Grid.ofRows
private theorem box27784_14_gram3_left_eq : splitChild? row27784Orientation.signs box27784_14_gram3_run0 0 0 3 4 (94779946780997) false = box27784_14_gram3_left := by decide +kernel

private def box27784_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram3_run0 0 0 3 4 (94779946780997) true).map Grid.toRows)
private def box27784_14_gram3_right : Option (Grid 12) := box27784_14_gram3_rightRows.map Grid.ofRows
private theorem box27784_14_gram3_right_eq : splitChild? row27784Orientation.signs box27784_14_gram3_run0 0 0 3 4 (94779946780997) true = box27784_14_gram3_right := by decide +kernel

private def box27784_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram3_left.bind (run row27784Orientation.signs 28 0x752152b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a18454a3b193984391438143804354314031))).map Grid.toRows)
private def box27784_14_gram4_run0 : Option (Grid 12) := box27784_14_gram4_run0Rows.map Grid.ofRows
private theorem box27784_14_gram4_run0_eq : (box27784_14_gram3_left.bind (run row27784Orientation.signs 28 0x752152b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a18454a3b193984391438143804354314031)) = box27784_14_gram4_run0 := by decide +kernel

private theorem box27784_14_gram4_run : box27784_14_gram3_left.bind (run row27784Orientation.signs 28 0x752152b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a18454a3b193984391438143804354314031) = box27784_14_gram4_run0 :=
  box27784_14_gram4_run0_eq

def box27784_14_gram4 : Tree 12 := .close 28 0x752152b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a18454a3b193984391438143804354314031
private theorem box27784_14_gram4_checked : box27784_14_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27784_14_gram4_run (by decide +kernel)

private def box27784_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram3_right.bind (run row27784Orientation.signs 32 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3ba93b193a27354a1b281b5718271b49021803270a940b398b198b09871a470a4b384a3847384a184b084b1938193b08398439143904380438271534140312180))).map Grid.toRows)
private def box27784_14_gram5_run0 : Option (Grid 12) := box27784_14_gram5_run0Rows.map Grid.ofRows
private theorem box27784_14_gram5_run0_eq : (box27784_14_gram3_right.bind (run row27784Orientation.signs 32 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3ba93b193a27354a1b281b5718271b49021803270a940b398b198b09871a470a4b384a3847384a184b084b1938193b08398439143904380438271534140312180)) = box27784_14_gram5_run0 := by decide +kernel

private def box27784_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram5_run0.bind (run row27784Orientation.signs 20 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3))).map Grid.toRows)
private def box27784_14_gram5_run32 : Option (Grid 12) := box27784_14_gram5_run32Rows.map Grid.ofRows
private theorem box27784_14_gram5_run32_eq : (box27784_14_gram5_run0.bind (run row27784Orientation.signs 20 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3)) = box27784_14_gram5_run32 := by decide +kernel

private theorem box27784_14_gram5_run : box27784_14_gram3_right.bind (run row27784Orientation.signs 52 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3ba93b193a27354a1b281b5718271b49021803270a940b398b198b09871a470a4b384a3847384a184b084b1938193b08398439143904380438271534140312180) = box27784_14_gram5_run32 :=
  run_from_eq row27784Orientation.signs 32 20 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3ba93b193a27354a1b281b5718271b49021803270a940b398b198b09871a470a4b384a3847384a184b084b1938193b08398439143904380438271534140312180 box27784_14_gram5_run0_eq (box27784_14_gram5_run32_eq)

def box27784_14_gram5 : Tree 12 := .close 52 0x7251752152b6217575a352a3a273b562b281b5718271534132a02180b7a852b6b276ba8475a352a3ba93b193a27354a1b281b5718271b49021803270a940b398b198b09871a470a4b384a3847384a184b084b1938193b08398439143904380438271534140312180
private theorem box27784_14_gram5_checked : box27784_14_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27784_14_gram5_run (by decide +kernel)

def box27784_14_gram3 : Tree 12 := .split 17 0x827154a390a321a021808270984073a471a470a4b384a384a184a084814380434031 3 4 (94779946780997) box27784_14_gram4 box27784_14_gram5
private theorem box27784_14_gram3_checked : box27784_14_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27784_14_gram3_run box27784_14_gram3_left_eq box27784_14_gram3_right_eq box27784_14_gram4_checked box27784_14_gram5_checked

def box27784_14_gram1 : Tree 12 := .split 4 0xa051439021305043 3 4 (80476022692285) box27784_14_gram2 box27784_14_gram3
private theorem box27784_14_gram1_checked : box27784_14_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_14_gram1_run box27784_14_gram1_left_eq box27784_14_gram1_right_eq box27784_14_gram2_checked box27784_14_gram3_checked

private def box27784_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384))).map Grid.toRows)
private def box27784_14_gram6_run0 : Option (Grid 12) := box27784_14_gram6_run0Rows.map Grid.ofRows
private theorem box27784_14_gram6_run0_eq : (box27784_14_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384)) = box27784_14_gram6_run0 := by decide +kernel

private theorem box27784_14_gram6_run : box27784_14_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384) = box27784_14_gram6_run0 :=
  box27784_14_gram6_run0_eq

private def box27784_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram6_run0 0 0 3 4 (131066237627460) false).map Grid.toRows)
private def box27784_14_gram6_left : Option (Grid 12) := box27784_14_gram6_leftRows.map Grid.ofRows
private theorem box27784_14_gram6_left_eq : splitChild? row27784Orientation.signs box27784_14_gram6_run0 0 0 3 4 (131066237627460) false = box27784_14_gram6_left := by decide +kernel

private def box27784_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram6_run0 0 0 3 4 (131066237627460) true).map Grid.toRows)
private def box27784_14_gram6_right : Option (Grid 12) := box27784_14_gram6_rightRows.map Grid.ofRows
private theorem box27784_14_gram6_right_eq : splitChild? row27784Orientation.signs box27784_14_gram6_run0 0 0 3 4 (131066237627460) true = box27784_14_gram6_right := by decide +kernel

private def box27784_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031))).map Grid.toRows)
private def box27784_14_gram7_run0 : Option (Grid 12) := box27784_14_gram7_run0Rows.map Grid.ofRows
private theorem box27784_14_gram7_run0_eq : (box27784_14_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031)) = box27784_14_gram7_run0 := by decide +kernel

private theorem box27784_14_gram7_run : box27784_14_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031) = box27784_14_gram7_run0 :=
  box27784_14_gram7_run0_eq

private def box27784_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram7_run0 0 0 3 4 (120075054248585) false).map Grid.toRows)
private def box27784_14_gram7_left : Option (Grid 12) := box27784_14_gram7_leftRows.map Grid.ofRows
private theorem box27784_14_gram7_left_eq : splitChild? row27784Orientation.signs box27784_14_gram7_run0 0 0 3 4 (120075054248585) false = box27784_14_gram7_left := by decide +kernel

private def box27784_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_14_gram7_run0 0 0 3 4 (120075054248585) true).map Grid.toRows)
private def box27784_14_gram7_right : Option (Grid 12) := box27784_14_gram7_rightRows.map Grid.ofRows
private theorem box27784_14_gram7_right_eq : splitChild? row27784Orientation.signs box27784_14_gram7_run0 0 0 3 4 (120075054248585) true = box27784_14_gram7_right := by decide +kernel

private def box27784_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram7_left.bind (run row27784Orientation.signs 30 0xa152214052b652a342a3b273a273b57132a0b7a8ba84b384738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143904380434031))).map Grid.toRows)
private def box27784_14_gram8_run0 : Option (Grid 12) := box27784_14_gram8_run0Rows.map Grid.ofRows
private theorem box27784_14_gram8_run0_eq : (box27784_14_gram7_left.bind (run row27784Orientation.signs 30 0xa152214052b652a342a3b273a273b57132a0b7a8ba84b384738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143904380434031)) = box27784_14_gram8_run0 := by decide +kernel

private theorem box27784_14_gram8_run : box27784_14_gram7_left.bind (run row27784Orientation.signs 30 0xa152214052b652a342a3b273a273b57132a0b7a8ba84b384738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143904380434031) = box27784_14_gram8_run0 :=
  box27784_14_gram8_run0_eq

def box27784_14_gram8 : Tree 12 := .close 30 0xa152214052b652a342a3b273a273b57132a0b7a8ba84b384738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143904380434031
private theorem box27784_14_gram8_checked : box27784_14_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box27784_14_gram8_run (by decide +kernel)

private def box27784_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram7_right.bind (run row27784Orientation.signs 28 0x52b652a3b273a273b571537132a0a3b873b8b7a871a4b394b194ba84a184a27332a0b490b3847384b08391438143b043a043904380434031))).map Grid.toRows)
private def box27784_14_gram9_run0 : Option (Grid 12) := box27784_14_gram9_run0Rows.map Grid.ofRows
private theorem box27784_14_gram9_run0_eq : (box27784_14_gram7_right.bind (run row27784Orientation.signs 28 0x52b652a3b273a273b571537132a0a3b873b8b7a871a4b394b194ba84a184a27332a0b490b3847384b08391438143b043a043904380434031)) = box27784_14_gram9_run0 := by decide +kernel

private theorem box27784_14_gram9_run : box27784_14_gram7_right.bind (run row27784Orientation.signs 28 0x52b652a3b273a273b571537132a0a3b873b8b7a871a4b394b194ba84a184a27332a0b490b3847384b08391438143b043a043904380434031) = box27784_14_gram9_run0 :=
  box27784_14_gram9_run0_eq

def box27784_14_gram9 : Tree 12 := .close 28 0x52b652a3b273a273b571537132a0a3b873b8b7a871a4b394b194ba84a184a27332a0b490b3847384b08391438143b043a043904380434031
private theorem box27784_14_gram9_checked : box27784_14_gram9.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box27784_14_gram9_run (by decide +kernel)

def box27784_14_gram7 : Tree 12 := .split 7 0xa3b8ba84b490b0838043a0414031 3 4 (120075054248585) box27784_14_gram8 box27784_14_gram9
private theorem box27784_14_gram7_checked : box27784_14_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27784_14_gram7_run box27784_14_gram7_left_eq box27784_14_gram7_right_eq box27784_14_gram8_checked box27784_14_gram9_checked

private def box27784_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_14_gram6_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_14_gram10_run0 : Option (Grid 12) := box27784_14_gram10_run0Rows.map Grid.ofRows
private theorem box27784_14_gram10_run0_eq : (box27784_14_gram6_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_14_gram10_run0 := by decide +kernel

private theorem box27784_14_gram10_run : box27784_14_gram6_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_14_gram10_run0 :=
  box27784_14_gram10_run0_eq

def box27784_14_gram10 : Tree 12 := .close 1 0x8043
private theorem box27784_14_gram10_checked : box27784_14_gram10.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27784_14_gram10_run (by decide +kernel)

def box27784_14_gram6 : Tree 12 := .split 3 0xba73b3847384 3 4 (131066237627460) box27784_14_gram7 box27784_14_gram10
private theorem box27784_14_gram6_checked : box27784_14_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_14_gram6_run box27784_14_gram6_left_eq box27784_14_gram6_right_eq box27784_14_gram7_checked box27784_14_gram10_checked

def box27784_14_gram0 : Tree 12 := .split 4 0x54a1a184a187b184 3 4 (109083870869710) box27784_14_gram1 box27784_14_gram6
private theorem box27784_14_gram0_checked : box27784_14_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_14_start = true :=
  Tree.checkToFrom_split_eq box27784_14_gram0_run box27784_14_gram0_left_eq box27784_14_gram0_right_eq box27784_14_gram1_checked box27784_14_gram6_checked

def box27784_14 : CoherenceTree 12 := .box box27784_14_gram0

theorem box27784_14_checked : box27784_14.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27784_14_gram0)
    box27784_14_start_eq box27784_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
