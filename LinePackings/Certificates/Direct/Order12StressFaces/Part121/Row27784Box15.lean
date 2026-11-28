module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27784Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27784 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27784_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27784Pattern row27784Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27784_15_start : Option (Grid 12) := box27784_15_startRows.map Grid.ofRows
private theorem box27784_15_start_eq : (some (angleStart row27784Pattern row27784Cuts (209329421742506, 209698857649439))) = box27784_15_start := by decide +kernel

private def box27784_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_start.bind (run row27784Orientation.signs 5 0x76b2b276a184a187b184))).map Grid.toRows)
private def box27784_15_gram0_run0 : Option (Grid 12) := box27784_15_gram0_run0Rows.map Grid.ofRows
private theorem box27784_15_gram0_run0_eq : (box27784_15_start.bind (run row27784Orientation.signs 5 0x76b2b276a184a187b184)) = box27784_15_gram0_run0 := by decide +kernel

private theorem box27784_15_gram0_run : box27784_15_start.bind (run row27784Orientation.signs 5 0x76b2b276a184a187b184) = box27784_15_gram0_run0 :=
  box27784_15_gram0_run0_eq

private def box27784_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram0_run0 0 0 3 4 (108900946343560) false).map Grid.toRows)
private def box27784_15_gram0_left : Option (Grid 12) := box27784_15_gram0_leftRows.map Grid.ofRows
private theorem box27784_15_gram0_left_eq : splitChild? row27784Orientation.signs box27784_15_gram0_run0 0 0 3 4 (108900946343560) false = box27784_15_gram0_left := by decide +kernel

private def box27784_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram0_run0 0 0 3 4 (108900946343560) true).map Grid.toRows)
private def box27784_15_gram0_right : Option (Grid 12) := box27784_15_gram0_rightRows.map Grid.ofRows
private theorem box27784_15_gram0_right_eq : splitChild? row27784Orientation.signs box27784_15_gram0_run0 0 0 3 4 (108900946343560) true = box27784_15_gram0_right := by decide +kernel

private def box27784_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043))).map Grid.toRows)
private def box27784_15_gram1_run0 : Option (Grid 12) := box27784_15_gram1_run0Rows.map Grid.ofRows
private theorem box27784_15_gram1_run0_eq : (box27784_15_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043)) = box27784_15_gram1_run0 := by decide +kernel

private theorem box27784_15_gram1_run : box27784_15_gram0_left.bind (run row27784Orientation.signs 3 0xa05143905043) = box27784_15_gram1_run0 :=
  box27784_15_gram1_run0_eq

private def box27784_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram1_run0 0 0 3 4 (80793738793911) false).map Grid.toRows)
private def box27784_15_gram1_left : Option (Grid 12) := box27784_15_gram1_leftRows.map Grid.ofRows
private theorem box27784_15_gram1_left_eq : splitChild? row27784Orientation.signs box27784_15_gram1_run0 0 0 3 4 (80793738793911) false = box27784_15_gram1_left := by decide +kernel

private def box27784_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram1_run0 0 0 3 4 (80793738793911) true).map Grid.toRows)
private def box27784_15_gram1_right : Option (Grid 12) := box27784_15_gram1_rightRows.map Grid.ofRows
private theorem box27784_15_gram1_right_eq : splitChild? row27784Orientation.signs box27784_15_gram1_run0 0 0 3 4 (80793738793911) true = box27784_15_gram1_right := by decide +kernel

private def box27784_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram1_left.bind (run row27784Orientation.signs 9 0x40a550a4a08454a34093a083804354314031))).map Grid.toRows)
private def box27784_15_gram2_run0 : Option (Grid 12) := box27784_15_gram2_run0Rows.map Grid.ofRows
private theorem box27784_15_gram2_run0_eq : (box27784_15_gram1_left.bind (run row27784Orientation.signs 9 0x40a550a4a08454a34093a083804354314031)) = box27784_15_gram2_run0 := by decide +kernel

private theorem box27784_15_gram2_run : box27784_15_gram1_left.bind (run row27784Orientation.signs 9 0x40a550a4a08454a34093a083804354314031) = box27784_15_gram2_run0 :=
  box27784_15_gram2_run0_eq

def box27784_15_gram2 : Tree 12 := .close 9 0x40a550a4a08454a34093a083804354314031
private theorem box27784_15_gram2_checked : box27784_15_gram2.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27784_15_gram2_run (by decide +kernel)

private def box27784_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram1_right.bind (run row27784Orientation.signs 11 0x9840b1938043a031803173a4b384a384914381434031))).map Grid.toRows)
private def box27784_15_gram3_run0 : Option (Grid 12) := box27784_15_gram3_run0Rows.map Grid.ofRows
private theorem box27784_15_gram3_run0_eq : (box27784_15_gram1_right.bind (run row27784Orientation.signs 11 0x9840b1938043a031803173a4b384a384914381434031)) = box27784_15_gram3_run0 := by decide +kernel

private theorem box27784_15_gram3_run : box27784_15_gram1_right.bind (run row27784Orientation.signs 11 0x9840b1938043a031803173a4b384a384914381434031) = box27784_15_gram3_run0 :=
  box27784_15_gram3_run0_eq

private def box27784_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram3_run0 0 0 3 4 (94847342568735) false).map Grid.toRows)
private def box27784_15_gram3_left : Option (Grid 12) := box27784_15_gram3_leftRows.map Grid.ofRows
private theorem box27784_15_gram3_left_eq : splitChild? row27784Orientation.signs box27784_15_gram3_run0 0 0 3 4 (94847342568735) false = box27784_15_gram3_left := by decide +kernel

private def box27784_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram3_run0 0 0 3 4 (94847342568735) true).map Grid.toRows)
private def box27784_15_gram3_right : Option (Grid 12) := box27784_15_gram3_rightRows.map Grid.ofRows
private theorem box27784_15_gram3_right_eq : splitChild? row27784Orientation.signs box27784_15_gram3_run0 0 0 3 4 (94847342568735) true = box27784_15_gram3_right := by decide +kernel

private def box27784_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram3_left.bind (run row27784Orientation.signs 31 0x71525271218052b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a184a08454a39843914381438043827154314031))).map Grid.toRows)
private def box27784_15_gram4_run0 : Option (Grid 12) := box27784_15_gram4_run0Rows.map Grid.ofRows
private theorem box27784_15_gram4_run0_eq : (box27784_15_gram3_left.bind (run row27784Orientation.signs 31 0x71525271218052b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a184a08454a39843914381438043827154314031)) = box27784_15_gram4_run0 := by decide +kernel

private theorem box27784_15_gram4_run : box27784_15_gram3_left.bind (run row27784Orientation.signs 31 0x71525271218052b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a184a08454a39843914381438043827154314031) = box27784_15_gram4_run0 :=
  box27784_15_gram4_run0_eq

def box27784_15_gram4 : Tree 12 := .close 31 0x71525271218052b675a454a3b593954354a1b28195718271534121808270b398b19871a470a49784a384a184a08454a39843914381438043827154314031
private theorem box27784_15_gram4_checked : box27784_15_gram4.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27784_15_gram4_run (by decide +kernel)

private def box27784_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram3_right.bind (run row27784Orientation.signs 32 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a86175ba8475a3b193a27354a18271762132a0ba90b490218082703270a940b39861a571a470a4b384a3847384a184b084a0848193b08398439143804382714031))).map Grid.toRows)
private def box27784_15_gram5_run0 : Option (Grid 12) := box27784_15_gram5_run0Rows.map Grid.ofRows
private theorem box27784_15_gram5_run0_eq : (box27784_15_gram3_right.bind (run row27784Orientation.signs 32 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a86175ba8475a3b193a27354a18271762132a0ba90b490218082703270a940b39861a571a470a4b384a3847384a184b084a0848193b08398439143804382714031)) = box27784_15_gram5_run0 := by decide +kernel

private def box27784_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram5_run0.bind (run row27784Orientation.signs 25 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a8))).map Grid.toRows)
private def box27784_15_gram5_run32 : Option (Grid 12) := box27784_15_gram5_run32Rows.map Grid.ofRows
private theorem box27784_15_gram5_run32_eq : (box27784_15_gram5_run0.bind (run row27784Orientation.signs 25 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a8)) = box27784_15_gram5_run32 := by decide +kernel

private theorem box27784_15_gram5_run : box27784_15_gram3_right.bind (run row27784Orientation.signs 57 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a86175ba8475a3b193a27354a18271762132a0ba90b490218082703270a940b39861a571a470a4b384a3847384a184b084a0848193b08398439143804382714031) = box27784_15_gram5_run32 :=
  run_from_eq row27784Orientation.signs 32 25 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a86175ba8475a3b193a27354a18271762132a0ba90b490218082703270a940b39861a571a470a4b384a3847384a184b084a0848193b08398439143804382714031 box27784_15_gram5_run0_eq (box27784_15_gram5_run32_eq)

def box27784_15_gram5 : Tree 12 := .close 57 0xb76276b1b781b2818271b761762161b7b17661752175b781762152b6b176617575a352a3b281b5718271534176212180b7a86175ba8475a3b193a27354a18271762132a0ba90b490218082703270a940b39861a571a470a4b384a3847384a184b084a0848193b08398439143804382714031
private theorem box27784_15_gram5_checked : box27784_15_gram5.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27784_15_gram5_run (by decide +kernel)

def box27784_15_gram3 : Tree 12 := .split 11 0x9840b1938043a031803173a4b384a384914381434031 3 4 (94847342568735) box27784_15_gram4 box27784_15_gram5
private theorem box27784_15_gram3_checked : box27784_15_gram3.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27784_15_gram3_run box27784_15_gram3_left_eq box27784_15_gram3_right_eq box27784_15_gram4_checked box27784_15_gram5_checked

def box27784_15_gram1 : Tree 12 := .split 3 0xa05143905043 3 4 (80793738793911) box27784_15_gram2 box27784_15_gram3
private theorem box27784_15_gram1_checked : box27784_15_gram1.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27784_15_gram1_run box27784_15_gram1_left_eq box27784_15_gram1_right_eq box27784_15_gram2_checked box27784_15_gram3_checked

private def box27784_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384))).map Grid.toRows)
private def box27784_15_gram6_run0 : Option (Grid 12) := box27784_15_gram6_run0Rows.map Grid.ofRows
private theorem box27784_15_gram6_run0_eq : (box27784_15_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384)) = box27784_15_gram6_run0 := by decide +kernel

private theorem box27784_15_gram6_run : box27784_15_gram0_right.bind (run row27784Orientation.signs 3 0xba73b3847384) = box27784_15_gram6_run0 :=
  box27784_15_gram6_run0_eq

private def box27784_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram6_run0 0 0 3 4 (130117644376874) false).map Grid.toRows)
private def box27784_15_gram6_left : Option (Grid 12) := box27784_15_gram6_leftRows.map Grid.ofRows
private theorem box27784_15_gram6_left_eq : splitChild? row27784Orientation.signs box27784_15_gram6_run0 0 0 3 4 (130117644376874) false = box27784_15_gram6_left := by decide +kernel

private def box27784_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram6_run0 0 0 3 4 (130117644376874) true).map Grid.toRows)
private def box27784_15_gram6_right : Option (Grid 12) := box27784_15_gram6_rightRows.map Grid.ofRows
private theorem box27784_15_gram6_right_eq : splitChild? row27784Orientation.signs box27784_15_gram6_run0 0 0 3 4 (130117644376874) true = box27784_15_gram6_right := by decide +kernel

private def box27784_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031))).map Grid.toRows)
private def box27784_15_gram7_run0 : Option (Grid 12) := box27784_15_gram7_run0Rows.map Grid.ofRows
private theorem box27784_15_gram7_run0_eq : (box27784_15_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031)) = box27784_15_gram7_run0 := by decide +kernel

private theorem box27784_15_gram7_run : box27784_15_gram6_left.bind (run row27784Orientation.signs 7 0xa3b8ba84b490b0838043a0414031) = box27784_15_gram7_run0 :=
  box27784_15_gram7_run0_eq

private def box27784_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram7_run0 0 0 3 4 (119509295360217) false).map Grid.toRows)
private def box27784_15_gram7_left : Option (Grid 12) := box27784_15_gram7_leftRows.map Grid.ofRows
private theorem box27784_15_gram7_left_eq : splitChild? row27784Orientation.signs box27784_15_gram7_run0 0 0 3 4 (119509295360217) false = box27784_15_gram7_left := by decide +kernel

private def box27784_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27784Orientation.signs box27784_15_gram7_run0 0 0 3 4 (119509295360217) true).map Grid.toRows)
private def box27784_15_gram7_right : Option (Grid 12) := box27784_15_gram7_rightRows.map Grid.ofRows
private theorem box27784_15_gram7_right_eq : splitChild? row27784Orientation.signs box27784_15_gram7_run0 0 0 3 4 (119509295360217) true = box27784_15_gram7_right := by decide +kernel

private def box27784_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram7_left.bind (run row27784Orientation.signs 32 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0214052b6b27675a352a3b273a273b571537142a032a0b7a8ba84738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27784_15_gram8_run0 : Option (Grid 12) := box27784_15_gram8_run0Rows.map Grid.ofRows
private theorem box27784_15_gram8_run0_eq : (box27784_15_gram7_left.bind (run row27784Orientation.signs 32 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0214052b6b27675a352a3b273a273b571537142a032a0b7a8ba84738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031)) = box27784_15_gram8_run0 := by decide +kernel

private def box27784_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram8_run0.bind (run row27784Orientation.signs 12 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0))).map Grid.toRows)
private def box27784_15_gram8_run32 : Option (Grid 12) := box27784_15_gram8_run32Rows.map Grid.ofRows
private theorem box27784_15_gram8_run32_eq : (box27784_15_gram8_run0.bind (run row27784Orientation.signs 12 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0)) = box27784_15_gram8_run32 := by decide +kernel

private theorem box27784_15_gram8_run : box27784_15_gram7_left.bind (run row27784Orientation.signs 44 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0214052b6b27675a352a3b273a273b571537142a032a0b7a8ba84738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031) = box27784_15_gram8_run32 :=
  run_from_eq row27784Orientation.signs 32 12 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0214052b6b27675a352a3b273a273b571537142a032a0b7a8ba84738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031 box27784_15_gram8_run0_eq (box27784_15_gram8_run32_eq)

def box27784_15_gram8 : Tree 12 := .close 44 0x21b721a5b26571a452a3a27353a2b562a152b571537132a0214052b6b27675a352a3b273a273b571537142a032a0b7a8ba84738475a3a27332a0b49073a471a4a3847384a184a084b193b08391438143a043904380434031
private theorem box27784_15_gram8_checked : box27784_15_gram8.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27784_15_gram8_run (by decide +kernel)

private def box27784_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram7_right.bind (run row27784Orientation.signs 25 0x52b652a3b273a273b57132a0a3b873b8b7a8b394b194ba845341b49071a4b3847384b084a08454a39143b043904380434031))).map Grid.toRows)
private def box27784_15_gram9_run0 : Option (Grid 12) := box27784_15_gram9_run0Rows.map Grid.ofRows
private theorem box27784_15_gram9_run0_eq : (box27784_15_gram7_right.bind (run row27784Orientation.signs 25 0x52b652a3b273a273b57132a0a3b873b8b7a8b394b194ba845341b49071a4b3847384b084a08454a39143b043904380434031)) = box27784_15_gram9_run0 := by decide +kernel

private theorem box27784_15_gram9_run : box27784_15_gram7_right.bind (run row27784Orientation.signs 25 0x52b652a3b273a273b57132a0a3b873b8b7a8b394b194ba845341b49071a4b3847384b084a08454a39143b043904380434031) = box27784_15_gram9_run0 :=
  box27784_15_gram9_run0_eq

def box27784_15_gram9 : Tree 12 := .close 25 0x52b652a3b273a273b57132a0a3b873b8b7a8b394b194ba845341b49071a4b3847384b084a08454a39143b043904380434031
private theorem box27784_15_gram9_checked : box27784_15_gram9.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27784_15_gram9_run (by decide +kernel)

def box27784_15_gram7 : Tree 12 := .split 7 0xa3b8ba84b490b0838043a0414031 3 4 (119509295360217) box27784_15_gram8 box27784_15_gram9
private theorem box27784_15_gram7_checked : box27784_15_gram7.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27784_15_gram7_run box27784_15_gram7_left_eq box27784_15_gram7_right_eq box27784_15_gram8_checked box27784_15_gram9_checked

private def box27784_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27784_15_gram6_right.bind (run row27784Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27784_15_gram10_run0 : Option (Grid 12) := box27784_15_gram10_run0Rows.map Grid.ofRows
private theorem box27784_15_gram10_run0_eq : (box27784_15_gram6_right.bind (run row27784Orientation.signs 1 0x8043)) = box27784_15_gram10_run0 := by decide +kernel

private theorem box27784_15_gram10_run : box27784_15_gram6_right.bind (run row27784Orientation.signs 1 0x8043) = box27784_15_gram10_run0 :=
  box27784_15_gram10_run0_eq

def box27784_15_gram10 : Tree 12 := .close 1 0x8043
private theorem box27784_15_gram10_checked : box27784_15_gram10.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27784_15_gram10_run (by decide +kernel)

def box27784_15_gram6 : Tree 12 := .split 3 0xba73b3847384 3 4 (130117644376874) box27784_15_gram7 box27784_15_gram10
private theorem box27784_15_gram6_checked : box27784_15_gram6.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27784_15_gram6_run box27784_15_gram6_left_eq box27784_15_gram6_right_eq box27784_15_gram7_checked box27784_15_gram10_checked

def box27784_15_gram0 : Tree 12 := .split 5 0x76b2b276a184a187b184 3 4 (108900946343560) box27784_15_gram1 box27784_15_gram6
private theorem box27784_15_gram0_checked : box27784_15_gram0.checkToFrom row27784Orientation.signs (fun _ => false) box27784_15_start = true :=
  Tree.checkToFrom_split_eq box27784_15_gram0_run box27784_15_gram0_left_eq box27784_15_gram0_right_eq box27784_15_gram1_checked box27784_15_gram6_checked

def box27784_15 : CoherenceTree 12 := .box box27784_15_gram0

theorem box27784_15_checked : box27784_15.withAngles row27784Pattern row27784Orientation.signs row27784Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27784Pattern) (s := row27784Orientation.signs) (cuts := row27784Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27784_15_gram0)
    box27784_15_start_eq box27784_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
