module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.Bounds

/-! # Gram checks for row 30312 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_5_gram13_run : box30312_5_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram3_right

private def box30312_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram3_right 0 0 5 6 (80192514370582) false).map Grid.toRows)
private def box30312_5_gram13_left : Option (Grid 12) := box30312_5_gram13_leftRows.map Grid.ofRows
private theorem box30312_5_gram13_left_eq : splitChild? row30312Orientation.signs box30312_5_gram3_right 0 0 5 6 (80192514370582) false = box30312_5_gram13_left := by decide +kernel

private def box30312_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram3_right 0 0 5 6 (80192514370582) true).map Grid.toRows)
private def box30312_5_gram13_right : Option (Grid 12) := box30312_5_gram13_rightRows.map Grid.ofRows
private theorem box30312_5_gram13_right_eq : splitChild? row30312Orientation.signs box30312_5_gram3_right 0 0 5 6 (80192514370582) true = box30312_5_gram13_right := by decide +kernel

private theorem box30312_5_gram14_run : box30312_5_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram13_left

private def box30312_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram13_left 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box30312_5_gram14_left : Option (Grid 12) := box30312_5_gram14_leftRows.map Grid.ofRows
private theorem box30312_5_gram14_left_eq : splitChild? row30312Orientation.signs box30312_5_gram13_left 0 0 5 11 (-65738790323292) false = box30312_5_gram14_left := by decide +kernel

private def box30312_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram13_left 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box30312_5_gram14_right : Option (Grid 12) := box30312_5_gram14_rightRows.map Grid.ofRows
private theorem box30312_5_gram14_right_eq : splitChild? row30312Orientation.signs box30312_5_gram13_left 0 0 5 11 (-65738790323292) true = box30312_5_gram14_right := by decide +kernel

private def box30312_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_5_gram15_run0 : Option (Grid 12) := box30312_5_gram15_run0Rows.map Grid.ofRows
private theorem box30312_5_gram15_run0_eq : (box30312_5_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_5_gram15_run0 := by decide +kernel

private theorem box30312_5_gram15_run : box30312_5_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_5_gram15_run0 :=
  box30312_5_gram15_run0_eq

private def box30312_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram15_run0 0 0 1 6 (4864107278115) false).map Grid.toRows)
private def box30312_5_gram15_left : Option (Grid 12) := box30312_5_gram15_leftRows.map Grid.ofRows
private theorem box30312_5_gram15_left_eq : splitChild? row30312Orientation.signs box30312_5_gram15_run0 0 0 1 6 (4864107278115) false = box30312_5_gram15_left := by decide +kernel

private def box30312_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram15_run0 0 0 1 6 (4864107278115) true).map Grid.toRows)
private def box30312_5_gram15_right : Option (Grid 12) := box30312_5_gram15_rightRows.map Grid.ofRows
private theorem box30312_5_gram15_right_eq : splitChild? row30312Orientation.signs box30312_5_gram15_run0 0 0 1 6 (4864107278115) true = box30312_5_gram15_right := by decide +kernel

private theorem box30312_5_gram16_run : box30312_5_gram15_left.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram15_left :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram15_left

private def box30312_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram15_left 0 0 5 6 (50457426605033) false).map Grid.toRows)
private def box30312_5_gram16_left : Option (Grid 12) := box30312_5_gram16_leftRows.map Grid.ofRows
private theorem box30312_5_gram16_left_eq : splitChild? row30312Orientation.signs box30312_5_gram15_left 0 0 5 6 (50457426605033) false = box30312_5_gram16_left := by decide +kernel

private def box30312_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram15_left 0 0 5 6 (50457426605033) true).map Grid.toRows)
private def box30312_5_gram16_right : Option (Grid 12) := box30312_5_gram16_rightRows.map Grid.ofRows
private theorem box30312_5_gram16_right_eq : splitChild? row30312Orientation.signs box30312_5_gram15_left 0 0 5 6 (50457426605033) true = box30312_5_gram16_right := by decide +kernel

private def box30312_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_5_gram17_run0 : Option (Grid 12) := box30312_5_gram17_run0Rows.map Grid.ofRows
private theorem box30312_5_gram17_run0_eq : (box30312_5_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_5_gram17_run0 := by decide +kernel

private theorem box30312_5_gram17_run : box30312_5_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_5_gram17_run0 :=
  box30312_5_gram17_run0_eq

def box30312_5_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_5_gram17_checked : box30312_5_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram17_run (by decide +kernel)

private def box30312_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165))).map Grid.toRows)
private def box30312_5_gram18_run0 : Option (Grid 12) := box30312_5_gram18_run0Rows.map Grid.ofRows
private theorem box30312_5_gram18_run0_eq : (box30312_5_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165)) = box30312_5_gram18_run0 := by decide +kernel

private theorem box30312_5_gram18_run : box30312_5_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165) = box30312_5_gram18_run0 :=
  box30312_5_gram18_run0_eq

private def box30312_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram18_run0 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box30312_5_gram18_left : Option (Grid 12) := box30312_5_gram18_leftRows.map Grid.ofRows
private theorem box30312_5_gram18_left_eq : splitChild? row30312Orientation.signs box30312_5_gram18_run0 0 0 5 11 (-89116408366095) false = box30312_5_gram18_left := by decide +kernel

private def box30312_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram18_run0 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box30312_5_gram18_right : Option (Grid 12) := box30312_5_gram18_rightRows.map Grid.ofRows
private theorem box30312_5_gram18_right_eq : splitChild? row30312Orientation.signs box30312_5_gram18_run0 0 0 5 11 (-89116408366095) true = box30312_5_gram18_right := by decide +kernel

private def box30312_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_5_gram19_run0 : Option (Grid 12) := box30312_5_gram19_run0Rows.map Grid.ofRows
private theorem box30312_5_gram19_run0_eq : (box30312_5_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195)) = box30312_5_gram19_run0 := by decide +kernel

private theorem box30312_5_gram19_run : box30312_5_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195) = box30312_5_gram19_run0 :=
  box30312_5_gram19_run0_eq

def box30312_5_gram19 : Tree 12 := .close 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195
private theorem box30312_5_gram19_checked : box30312_5_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram19_run (by decide +kernel)

private def box30312_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram18_right.bind (run row30312Orientation.signs 14 0x327070323270703232707032327082a686a972a596a1a7b597b5b195))).map Grid.toRows)
private def box30312_5_gram20_run0 : Option (Grid 12) := box30312_5_gram20_run0Rows.map Grid.ofRows
private theorem box30312_5_gram20_run0_eq : (box30312_5_gram18_right.bind (run row30312Orientation.signs 14 0x327070323270703232707032327082a686a972a596a1a7b597b5b195)) = box30312_5_gram20_run0 := by decide +kernel

private theorem box30312_5_gram20_run : box30312_5_gram18_right.bind (run row30312Orientation.signs 14 0x327070323270703232707032327082a686a972a596a1a7b597b5b195) = box30312_5_gram20_run0 :=
  box30312_5_gram20_run0_eq

private def box30312_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram20_run0 0 0 1 6 (-14535996466266) false).map Grid.toRows)
private def box30312_5_gram20_left : Option (Grid 12) := box30312_5_gram20_leftRows.map Grid.ofRows
private theorem box30312_5_gram20_left_eq : splitChild? row30312Orientation.signs box30312_5_gram20_run0 0 0 1 6 (-14535996466266) false = box30312_5_gram20_left := by decide +kernel

private def box30312_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram20_run0 0 0 1 6 (-14535996466266) true).map Grid.toRows)
private def box30312_5_gram20_right : Option (Grid 12) := box30312_5_gram20_rightRows.map Grid.ofRows
private theorem box30312_5_gram20_right_eq : splitChild? row30312Orientation.signs box30312_5_gram20_run0 0 0 1 6 (-14535996466266) true = box30312_5_gram20_right := by decide +kernel

private def box30312_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a9758194ba619175b1657165))).map Grid.toRows)
private def box30312_5_gram21_run0 : Option (Grid 12) := box30312_5_gram21_run0Rows.map Grid.ofRows
private theorem box30312_5_gram21_run0_eq : (box30312_5_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a9758194ba619175b1657165)) = box30312_5_gram21_run0 := by decide +kernel

private theorem box30312_5_gram21_run : box30312_5_gram20_left.bind (run row30312Orientation.signs 9 0xb372b265b2a9a9758194ba619175b1657165) = box30312_5_gram21_run0 :=
  box30312_5_gram21_run0_eq

private def box30312_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram21_run0 0 0 5 6 (65324970487807) false).map Grid.toRows)
private def box30312_5_gram21_left : Option (Grid 12) := box30312_5_gram21_leftRows.map Grid.ofRows
private theorem box30312_5_gram21_left_eq : splitChild? row30312Orientation.signs box30312_5_gram21_run0 0 0 5 6 (65324970487807) false = box30312_5_gram21_left := by decide +kernel

private def box30312_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram21_run0 0 0 5 6 (65324970487807) true).map Grid.toRows)
private def box30312_5_gram21_right : Option (Grid 12) := box30312_5_gram21_rightRows.map Grid.ofRows
private theorem box30312_5_gram21_right_eq : splitChild? row30312Orientation.signs box30312_5_gram21_run0 0 0 5 6 (65324970487807) true = box30312_5_gram21_right := by decide +kernel

private def box30312_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram21_left.bind (run row30312Orientation.signs 5 0xa26565a2a2b6b265a265))).map Grid.toRows)
private def box30312_5_gram22_run0 : Option (Grid 12) := box30312_5_gram22_run0Rows.map Grid.ofRows
private theorem box30312_5_gram22_run0_eq : (box30312_5_gram21_left.bind (run row30312Orientation.signs 5 0xa26565a2a2b6b265a265)) = box30312_5_gram22_run0 := by decide +kernel

private theorem box30312_5_gram22_run : box30312_5_gram21_left.bind (run row30312Orientation.signs 5 0xa26565a2a2b6b265a265) = box30312_5_gram22_run0 :=
  box30312_5_gram22_run0_eq

def box30312_5_gram22 : Tree 12 := .close 5 0xa26565a2a2b6b265a265
private theorem box30312_5_gram22_checked : box30312_5_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram22_run (by decide +kernel)

private def box30312_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram21_right.bind (run row30312Orientation.signs 32 0x31a8a3988194a392938298729372873298418231321082ba81bab8a982a921b6b2a631768194637276b1ba6198413120321081bab8a931b772a5a9759175ba65a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_5_gram23_run0 : Option (Grid 12) := box30312_5_gram23_run0Rows.map Grid.ofRows
private theorem box30312_5_gram23_run0_eq : (box30312_5_gram21_right.bind (run row30312Orientation.signs 32 0x31a8a3988194a392938298729372873298418231321082ba81bab8a982a921b6b2a631768194637276b1ba6198413120321081bab8a931b772a5a9759175ba65a765b265a265b165a16571652165)) = box30312_5_gram23_run0 := by decide +kernel

private def box30312_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram23_run0.bind (run row30312Orientation.signs 7 0x31a8a3988194a392938298729372))).map Grid.toRows)
private def box30312_5_gram23_run32 : Option (Grid 12) := box30312_5_gram23_run32Rows.map Grid.ofRows
private theorem box30312_5_gram23_run32_eq : (box30312_5_gram23_run0.bind (run row30312Orientation.signs 7 0x31a8a3988194a392938298729372)) = box30312_5_gram23_run32 := by decide +kernel

private theorem box30312_5_gram23_run : box30312_5_gram21_right.bind (run row30312Orientation.signs 39 0x31a8a3988194a392938298729372873298418231321082ba81bab8a982a921b6b2a631768194637276b1ba6198413120321081bab8a931b772a5a9759175ba65a765b265a265b165a16571652165) = box30312_5_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0x31a8a3988194a392938298729372873298418231321082ba81bab8a982a921b6b2a631768194637276b1ba6198413120321081bab8a931b772a5a9759175ba65a765b265a265b165a16571652165 box30312_5_gram23_run0_eq (box30312_5_gram23_run32_eq)

def box30312_5_gram23 : Tree 12 := .close 39 0x31a8a3988194a392938298729372873298418231321082ba81bab8a982a921b6b2a631768194637276b1ba6198413120321081bab8a931b772a5a9759175ba65a765b265a265b165a16571652165
private theorem box30312_5_gram23_checked : box30312_5_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram23_run (by decide +kernel)

def box30312_5_gram21 : Tree 12 := .split 9 0xb372b265b2a9a9758194ba619175b1657165 5 6 (65324970487807) box30312_5_gram22 box30312_5_gram23
private theorem box30312_5_gram21_checked : box30312_5_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram21_run box30312_5_gram21_left_eq box30312_5_gram21_right_eq box30312_5_gram22_checked box30312_5_gram23_checked

private def box30312_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram20_right.bind (run row30312Orientation.signs 24 0x6372863132103176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761))).map Grid.toRows)
private def box30312_5_gram24_run0 : Option (Grid 12) := box30312_5_gram24_run0Rows.map Grid.ofRows
private theorem box30312_5_gram24_run0_eq : (box30312_5_gram20_right.bind (run row30312Orientation.signs 24 0x6372863132103176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761)) = box30312_5_gram24_run0 := by decide +kernel

private theorem box30312_5_gram24_run : box30312_5_gram20_right.bind (run row30312Orientation.signs 24 0x6372863132103176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761) = box30312_5_gram24_run0 :=
  box30312_5_gram24_run0_eq

private def box30312_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram24_run0 0 0 5 6 (65324970487807) false).map Grid.toRows)
private def box30312_5_gram24_left : Option (Grid 12) := box30312_5_gram24_leftRows.map Grid.ofRows
private theorem box30312_5_gram24_left_eq : splitChild? row30312Orientation.signs box30312_5_gram24_run0 0 0 5 6 (65324970487807) false = box30312_5_gram24_left := by decide +kernel

private def box30312_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram24_run0 0 0 5 6 (65324970487807) true).map Grid.toRows)
private def box30312_5_gram24_right : Option (Grid 12) := box30312_5_gram24_rightRows.map Grid.ofRows
private theorem box30312_5_gram24_right_eq : splitChild? row30312Orientation.signs box30312_5_gram24_run0 0 0 5 6 (65324970487807) true = box30312_5_gram24_right := by decide +kernel

private def box30312_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram24_left.bind (run row30312Orientation.signs 7 0x65b2b5a265a2ba62b2a6b265a265))).map Grid.toRows)
private def box30312_5_gram25_run0 : Option (Grid 12) := box30312_5_gram25_run0Rows.map Grid.ofRows
private theorem box30312_5_gram25_run0_eq : (box30312_5_gram24_left.bind (run row30312Orientation.signs 7 0x65b2b5a265a2ba62b2a6b265a265)) = box30312_5_gram25_run0 := by decide +kernel

private theorem box30312_5_gram25_run : box30312_5_gram24_left.bind (run row30312Orientation.signs 7 0x65b2b5a265a2ba62b2a6b265a265) = box30312_5_gram25_run0 :=
  box30312_5_gram25_run0_eq

def box30312_5_gram25 : Tree 12 := .close 7 0x65b2b5a265a2ba62b2a6b265a265
private theorem box30312_5_gram25_checked : box30312_5_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram25_run (by decide +kernel)

private def box30312_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram24_right.bind (run row30312Orientation.signs 32 0xb1a8b19581949184b853b3729832b861b3618631321085ba81bab8a9b2a682a65376317698a481949372637276b1a491ba6193618631312081bab8a985a672a5a9759175a765a265b16571652165))).map Grid.toRows)
private def box30312_5_gram26_run0 : Option (Grid 12) := box30312_5_gram26_run0Rows.map Grid.ofRows
private theorem box30312_5_gram26_run0_eq : (box30312_5_gram24_right.bind (run row30312Orientation.signs 32 0xb1a8b19581949184b853b3729832b861b3618631321085ba81bab8a9b2a682a65376317698a481949372637276b1a491ba6193618631312081bab8a985a672a5a9759175a765a265b16571652165)) = box30312_5_gram26_run0 := by decide +kernel

private def box30312_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram26_run0.bind (run row30312Orientation.signs 7 0xb1a8b19581949184b853b3729832))).map Grid.toRows)
private def box30312_5_gram26_run32 : Option (Grid 12) := box30312_5_gram26_run32Rows.map Grid.ofRows
private theorem box30312_5_gram26_run32_eq : (box30312_5_gram26_run0.bind (run row30312Orientation.signs 7 0xb1a8b19581949184b853b3729832)) = box30312_5_gram26_run32 := by decide +kernel

private theorem box30312_5_gram26_run : box30312_5_gram24_right.bind (run row30312Orientation.signs 39 0xb1a8b19581949184b853b3729832b861b3618631321085ba81bab8a9b2a682a65376317698a481949372637276b1a491ba6193618631312081bab8a985a672a5a9759175a765a265b16571652165) = box30312_5_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0xb1a8b19581949184b853b3729832b861b3618631321085ba81bab8a9b2a682a65376317698a481949372637276b1a491ba6193618631312081bab8a985a672a5a9759175a765a265b16571652165 box30312_5_gram26_run0_eq (box30312_5_gram26_run32_eq)

def box30312_5_gram26 : Tree 12 := .close 39 0xb1a8b19581949184b853b3729832b861b3618631321085ba81bab8a9b2a682a65376317698a481949372637276b1a491ba6193618631312081bab8a985a672a5a9759175a765a265b16571652165
private theorem box30312_5_gram26_checked : box30312_5_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram26_run (by decide +kernel)

def box30312_5_gram24 : Tree 12 := .split 24 0x6372863132103176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761 5 6 (65324970487807) box30312_5_gram25 box30312_5_gram26
private theorem box30312_5_gram24_checked : box30312_5_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram24_run box30312_5_gram24_left_eq box30312_5_gram24_right_eq box30312_5_gram25_checked box30312_5_gram26_checked

def box30312_5_gram20 : Tree 12 := .split 14 0x327070323270703232707032327082a686a972a596a1a7b597b5b195 1 6 (-14535996466266) box30312_5_gram21 box30312_5_gram24
private theorem box30312_5_gram20_checked : box30312_5_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram20_run box30312_5_gram20_left_eq box30312_5_gram20_right_eq box30312_5_gram21_checked box30312_5_gram24_checked

def box30312_5_gram18 : Tree 12 := .split 6 0xb372b2a9ba61a265b1657165 5 11 (-89116408366095) box30312_5_gram19 box30312_5_gram20
private theorem box30312_5_gram18_checked : box30312_5_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram18_run box30312_5_gram18_left_eq box30312_5_gram18_right_eq box30312_5_gram19_checked box30312_5_gram20_checked

def box30312_5_gram16 : Tree 12 := .split 0 0x0 5 6 (50457426605033) box30312_5_gram17 box30312_5_gram18
private theorem box30312_5_gram16_checked : box30312_5_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram16_run box30312_5_gram16_left_eq box30312_5_gram16_right_eq box30312_5_gram17_checked box30312_5_gram18_checked

private def box30312_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram15_right.bind (run row30312Orientation.signs 9 0x327064a9b372b2a9a975a26565a1ba61a761))).map Grid.toRows)
private def box30312_5_gram27_run0 : Option (Grid 12) := box30312_5_gram27_run0Rows.map Grid.ofRows
private theorem box30312_5_gram27_run0_eq : (box30312_5_gram15_right.bind (run row30312Orientation.signs 9 0x327064a9b372b2a9a975a26565a1ba61a761)) = box30312_5_gram27_run0 := by decide +kernel

private theorem box30312_5_gram27_run : box30312_5_gram15_right.bind (run row30312Orientation.signs 9 0x327064a9b372b2a9a975a26565a1ba61a761) = box30312_5_gram27_run0 :=
  box30312_5_gram27_run0_eq

private def box30312_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram27_run0 0 0 5 11 (-89116408366095) false).map Grid.toRows)
private def box30312_5_gram27_left : Option (Grid 12) := box30312_5_gram27_leftRows.map Grid.ofRows
private theorem box30312_5_gram27_left_eq : splitChild? row30312Orientation.signs box30312_5_gram27_run0 0 0 5 11 (-89116408366095) false = box30312_5_gram27_left := by decide +kernel

private def box30312_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram27_run0 0 0 5 11 (-89116408366095) true).map Grid.toRows)
private def box30312_5_gram27_right : Option (Grid 12) := box30312_5_gram27_rightRows.map Grid.ofRows
private theorem box30312_5_gram27_right_eq : splitChild? row30312Orientation.signs box30312_5_gram27_run0 0 0 5 11 (-89116408366095) true = box30312_5_gram27_right := by decide +kernel

private def box30312_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram27_left.bind (run row30312Orientation.signs 32 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5a975a39293726372a7b176b1a4b1425198413120321081ba54b9b8a986a9b4a9a49831b772a57195a9758194ba619651312093b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_5_gram28_run0 : Option (Grid 12) := box30312_5_gram28_run0Rows.map Grid.ofRows
private theorem box30312_5_gram28_run0_eq : (box30312_5_gram27_left.bind (run row30312Orientation.signs 32 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5a975a39293726372a7b176b1a4b1425198413120321081ba54b9b8a986a9b4a9a49831b772a57195a9758194ba619651312093b721a697b5a1b591b5b1a5b195)) = box30312_5_gram28_run0 := by decide +kernel

private def box30312_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram28_run0.bind (run row30312Orientation.signs 16 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5))).map Grid.toRows)
private def box30312_5_gram28_run32 : Option (Grid 12) := box30312_5_gram28_run32Rows.map Grid.ofRows
private theorem box30312_5_gram28_run32_eq : (box30312_5_gram28_run0.bind (run row30312Orientation.signs 16 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5)) = box30312_5_gram28_run32 := by decide +kernel

private theorem box30312_5_gram28_run : box30312_5_gram27_left.bind (run row30312Orientation.signs 48 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5a975a39293726372a7b176b1a4b1425198413120321081ba54b9b8a986a9b4a9a49831b772a57195a9758194ba619651312093b721a697b5a1b591b5b1a5b195) = box30312_5_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 16 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5a975a39293726372a7b176b1a4b1425198413120321081ba54b9b8a986a9b4a9a49831b772a57195a9758194ba619651312093b721a697b5a1b591b5b1a5b195 box30312_5_gram28_run0_eq (box30312_5_gram28_run32_eq)

def box30312_5_gram28 : Tree 12 := .close 48 0x429342834392937293424231321042bab4a982a943a8a49882a6b276317672a5a975a39293726372a7b176b1a4b1425198413120321081ba54b9b8a986a9b4a9a49831b772a57195a9758194ba619651312093b721a697b5a1b591b5b1a5b195
private theorem box30312_5_gram28_checked : box30312_5_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram28_run (by decide +kernel)

private def box30312_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram27_right.bind (run row30312Orientation.signs 1 0x97b5))).map Grid.toRows)
private def box30312_5_gram29_run0 : Option (Grid 12) := box30312_5_gram29_run0Rows.map Grid.ofRows
private theorem box30312_5_gram29_run0_eq : (box30312_5_gram27_right.bind (run row30312Orientation.signs 1 0x97b5)) = box30312_5_gram29_run0 := by decide +kernel

private theorem box30312_5_gram29_run : box30312_5_gram27_right.bind (run row30312Orientation.signs 1 0x97b5) = box30312_5_gram29_run0 :=
  box30312_5_gram29_run0_eq

private def box30312_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram29_run0 0 0 5 6 (58966962488371) false).map Grid.toRows)
private def box30312_5_gram29_left : Option (Grid 12) := box30312_5_gram29_leftRows.map Grid.ofRows
private theorem box30312_5_gram29_left_eq : splitChild? row30312Orientation.signs box30312_5_gram29_run0 0 0 5 6 (58966962488371) false = box30312_5_gram29_left := by decide +kernel

private def box30312_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram29_run0 0 0 5 6 (58966962488371) true).map Grid.toRows)
private def box30312_5_gram29_right : Option (Grid 12) := box30312_5_gram29_rightRows.map Grid.ofRows
private theorem box30312_5_gram29_right_eq : splitChild? row30312Orientation.signs box30312_5_gram29_run0 0 0 5 6 (58966962488371) true = box30312_5_gram29_right := by decide +kernel

private def box30312_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_5_gram30_run0 : Option (Grid 12) := box30312_5_gram30_run0Rows.map Grid.ofRows
private theorem box30312_5_gram30_run0_eq : (box30312_5_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_5_gram30_run0 := by decide +kernel

private theorem box30312_5_gram30_run : box30312_5_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_5_gram30_run0 :=
  box30312_5_gram30_run0_eq

def box30312_5_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_5_gram30_checked : box30312_5_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram30_run (by decide +kernel)

private def box30312_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram29_right.bind (run row30312Orientation.signs 32 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a392937231724271312032103172312032107492317242713120321031766372312032103176749263723210317663724271327031207032327093b7703276b1702174b9b4a942a972a5a975a765a265b165a16521656152))).map Grid.toRows)
private def box30312_5_gram31_run0 : Option (Grid 12) := box30312_5_gram31_run0Rows.map Grid.ofRows
private theorem box30312_5_gram31_run0_eq : (box30312_5_gram29_right.bind (run row30312Orientation.signs 32 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a392937231724271312032103172312032107492317242713120321031766372312032103176749263723210317663724271327031207032327093b7703276b1702174b9b4a942a972a5a975a765a265b165a16521656152)) = box30312_5_gram31_run0 := by decide +kernel

private def box30312_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram31_run0.bind (run row30312Orientation.signs 32 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a39293723172427131203210317231203210749231724271))).map Grid.toRows)
private def box30312_5_gram31_run32 : Option (Grid 12) := box30312_5_gram31_run32Rows.map Grid.ofRows
private theorem box30312_5_gram31_run32_eq : (box30312_5_gram31_run0.bind (run row30312Orientation.signs 32 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a39293723172427131203210317231203210749231724271)) = box30312_5_gram31_run32 := by decide +kernel

private def box30312_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram31_run32.bind (run row30312Orientation.signs 9 0x43a898a4a4927492a3923172934274324271))).map Grid.toRows)
private def box30312_5_gram31_run64 : Option (Grid 12) := box30312_5_gram31_run64Rows.map Grid.ofRows
private theorem box30312_5_gram31_run64_eq : (box30312_5_gram31_run32.bind (run row30312Orientation.signs 9 0x43a898a4a4927492a3923172934274324271)) = box30312_5_gram31_run64 := by decide +kernel

private theorem box30312_5_gram31_run : box30312_5_gram29_right.bind (run row30312Orientation.signs 73 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a392937231724271312032103172312032107492317242713120321031766372312032103176749263723210317663724271327031207032327093b7703276b1702174b9b4a942a972a5a975a765a265b165a16521656152) = box30312_5_gram31_run64 :=
  run_from_eq row30312Orientation.signs 32 41 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a392937231724271312032103172312032107492317242713120321031766372312032103176749263723210317663724271327031207032327093b7703276b1702174b9b4a942a972a5a975a765a265b165a16521656152 box30312_5_gram31_run0_eq (run_from_eq row30312Orientation.signs 32 9 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a39293723172427131203210317231203210749231724271 box30312_5_gram31_run32_eq (box30312_5_gram31_run64_eq))

private def box30312_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram31_run64 0 0 1 6 (21279810396038) false).map Grid.toRows)
private def box30312_5_gram31_left : Option (Grid 12) := box30312_5_gram31_leftRows.map Grid.ofRows
private theorem box30312_5_gram31_left_eq : splitChild? row30312Orientation.signs box30312_5_gram31_run64 0 0 1 6 (21279810396038) false = box30312_5_gram31_left := by decide +kernel

private def box30312_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram31_run64 0 0 1 6 (21279810396038) true).map Grid.toRows)
private def box30312_5_gram31_right : Option (Grid 12) := box30312_5_gram31_rightRows.map Grid.ofRows
private theorem box30312_5_gram31_right_eq : splitChild? row30312Orientation.signs box30312_5_gram31_run64 0 0 1 6 (21279810396038) true = box30312_5_gram31_right := by decide +kernel

private def box30312_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram31_left.bind (run row30312Orientation.signs 29 0x92739243937243729742934274324271321074b9b4a943a8b4a672a5a9757165a384a483a492a392439293723172743264714271ba61a7613210))).map Grid.toRows)
private def box30312_5_gram32_run0 : Option (Grid 12) := box30312_5_gram32_run0Rows.map Grid.ofRows
private theorem box30312_5_gram32_run0_eq : (box30312_5_gram31_left.bind (run row30312Orientation.signs 29 0x92739243937243729742934274324271321074b9b4a943a8b4a672a5a9757165a384a483a492a392439293723172743264714271ba61a7613210)) = box30312_5_gram32_run0 := by decide +kernel

private theorem box30312_5_gram32_run : box30312_5_gram31_left.bind (run row30312Orientation.signs 29 0x92739243937243729742934274324271321074b9b4a943a8b4a672a5a9757165a384a483a492a392439293723172743264714271ba61a7613210) = box30312_5_gram32_run0 :=
  box30312_5_gram32_run0_eq

def box30312_5_gram32 : Tree 12 := .close 29 0x92739243937243729742934274324271321074b9b4a943a8b4a672a5a9757165a384a483a492a392439293723172743264714271ba61a7613210
private theorem box30312_5_gram32_checked : box30312_5_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram32_run (by decide +kernel)

private def box30312_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram31_right.bind (run row30312Orientation.signs 27 0x8173874381437492439293727432427187413120321081bab8a943a821a672a5a975b165a1658143a4927492439274324271ba61a761))).map Grid.toRows)
private def box30312_5_gram33_run0 : Option (Grid 12) := box30312_5_gram33_run0Rows.map Grid.ofRows
private theorem box30312_5_gram33_run0_eq : (box30312_5_gram31_right.bind (run row30312Orientation.signs 27 0x8173874381437492439293727432427187413120321081bab8a943a821a672a5a975b165a1658143a4927492439274324271ba61a761)) = box30312_5_gram33_run0 := by decide +kernel

private theorem box30312_5_gram33_run : box30312_5_gram31_right.bind (run row30312Orientation.signs 27 0x8173874381437492439293727432427187413120321081bab8a943a821a672a5a975b165a1658143a4927492439274324271ba61a761) = box30312_5_gram33_run0 :=
  box30312_5_gram33_run0_eq

def box30312_5_gram33 : Tree 12 := .close 27 0x8173874381437492439293727432427187413120321081bab8a943a821a672a5a975b165a1658143a4927492439274324271ba61a761
private theorem box30312_5_gram33_checked : box30312_5_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram33_run (by decide +kernel)

def box30312_5_gram31 : Tree 12 := .split 73 0x43a898a4a4927492a39231729342743242713120321043a8a4927492a39293723172743242713120321043a8a392937231727432321043a87492a392937231724271312032103172312032107492317242713120321031766372312032103176749263723210317663724271327031207032327093b7703276b1702174b9b4a942a972a5a975a765a265b165a16521656152 1 6 (21279810396038) box30312_5_gram32 box30312_5_gram33
private theorem box30312_5_gram31_checked : box30312_5_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram31_run box30312_5_gram31_left_eq box30312_5_gram31_right_eq box30312_5_gram32_checked box30312_5_gram33_checked

def box30312_5_gram29 : Tree 12 := .split 1 0x97b5 5 6 (58966962488371) box30312_5_gram30 box30312_5_gram31
private theorem box30312_5_gram29_checked : box30312_5_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram29_run box30312_5_gram29_left_eq box30312_5_gram29_right_eq box30312_5_gram30_checked box30312_5_gram31_checked

def box30312_5_gram27 : Tree 12 := .split 9 0x327064a9b372b2a9a975a26565a1ba61a761 5 11 (-89116408366095) box30312_5_gram28 box30312_5_gram29
private theorem box30312_5_gram27_checked : box30312_5_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram27_run box30312_5_gram27_left_eq box30312_5_gram27_right_eq box30312_5_gram28_checked box30312_5_gram29_checked

def box30312_5_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (4864107278115) box30312_5_gram16 box30312_5_gram27
private theorem box30312_5_gram15_checked : box30312_5_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram15_run box30312_5_gram15_left_eq box30312_5_gram15_right_eq box30312_5_gram16_checked box30312_5_gram27_checked

private def box30312_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967565b7b59797b576b576a1b597a7b597b5b59797b5))).map Grid.toRows)
private def box30312_5_gram34_run0 : Option (Grid 12) := box30312_5_gram34_run0Rows.map Grid.ofRows
private theorem box30312_5_gram34_run0_eq : (box30312_5_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967565b7b59797b576b576a1b597a7b597b5b59797b5)) = box30312_5_gram34_run0 := by decide +kernel

private theorem box30312_5_gram34_run : box30312_5_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967565b7b59797b576b576a1b597a7b597b5b59797b5) = box30312_5_gram34_run0 :=
  box30312_5_gram34_run0_eq

def box30312_5_gram34 : Tree 12 := .close 20 0x65b265b996b7b297b27697b596b576b572a5967565b7b59797b576b576a1b597a7b597b5b59797b5
private theorem box30312_5_gram34_checked : box30312_5_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram34_run (by decide +kernel)

def box30312_5_gram14 : Tree 12 := .split 0 0x0 5 11 (-65738790323292) box30312_5_gram15 box30312_5_gram34
private theorem box30312_5_gram14_checked : box30312_5_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram14_run box30312_5_gram14_left_eq box30312_5_gram14_right_eq box30312_5_gram15_checked box30312_5_gram34_checked

private def box30312_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram13_right.bind (run row30312Orientation.signs 5 0x3270607272a5a7616175))).map Grid.toRows)
private def box30312_5_gram35_run0 : Option (Grid 12) := box30312_5_gram35_run0Rows.map Grid.ofRows
private theorem box30312_5_gram35_run0_eq : (box30312_5_gram13_right.bind (run row30312Orientation.signs 5 0x3270607272a5a7616175)) = box30312_5_gram35_run0 := by decide +kernel

private theorem box30312_5_gram35_run : box30312_5_gram13_right.bind (run row30312Orientation.signs 5 0x3270607272a5a7616175) = box30312_5_gram35_run0 :=
  box30312_5_gram35_run0_eq

private def box30312_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram35_run0 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box30312_5_gram35_left : Option (Grid 12) := box30312_5_gram35_leftRows.map Grid.ofRows
private theorem box30312_5_gram35_left_eq : splitChild? row30312Orientation.signs box30312_5_gram35_run0 0 0 5 11 (-65738790323292) false = box30312_5_gram35_left := by decide +kernel

private def box30312_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram35_run0 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box30312_5_gram35_right : Option (Grid 12) := box30312_5_gram35_rightRows.map Grid.ofRows
private theorem box30312_5_gram35_right_eq : splitChild? row30312Orientation.signs box30312_5_gram35_run0 0 0 5 11 (-65738790323292) true = box30312_5_gram35_right := by decide +kernel

private def box30312_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram35_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_5_gram36_run0 : Option (Grid 12) := box30312_5_gram36_run0Rows.map Grid.ofRows
private theorem box30312_5_gram36_run0_eq : (box30312_5_gram35_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_5_gram36_run0 := by decide +kernel

private theorem box30312_5_gram36_run : box30312_5_gram35_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_5_gram36_run0 :=
  box30312_5_gram36_run0_eq

private def box30312_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram36_run0 0 0 1 6 (11155324031027) false).map Grid.toRows)
private def box30312_5_gram36_left : Option (Grid 12) := box30312_5_gram36_leftRows.map Grid.ofRows
private theorem box30312_5_gram36_left_eq : splitChild? row30312Orientation.signs box30312_5_gram36_run0 0 0 1 6 (11155324031027) false = box30312_5_gram36_left := by decide +kernel

private def box30312_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram36_run0 0 0 1 6 (11155324031027) true).map Grid.toRows)
private def box30312_5_gram36_right : Option (Grid 12) := box30312_5_gram36_rightRows.map Grid.ofRows
private theorem box30312_5_gram36_right_eq : splitChild? row30312Orientation.signs box30312_5_gram36_run0 0 0 1 6 (11155324031027) true = box30312_5_gram36_right := by decide +kernel

private def box30312_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram36_left.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176217672a54295a9759175a265b1657165637276b154916571ba61a761975132703120b1a972a5a9759175a265b16571652165706260526571ba61a76150617651))).map Grid.toRows)
private def box30312_5_gram37_run0 : Option (Grid 12) := box30312_5_gram37_run0Rows.map Grid.ofRows
private theorem box30312_5_gram37_run0_eq : (box30312_5_gram36_left.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176217672a54295a9759175a265b1657165637276b154916571ba61a761975132703120b1a972a5a9759175a265b16571652165706260526571ba61a76150617651)) = box30312_5_gram37_run0 := by decide +kernel

private def box30312_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram37_run0.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176))).map Grid.toRows)
private def box30312_5_gram37_run32 : Option (Grid 12) := box30312_5_gram37_run32Rows.map Grid.ofRows
private theorem box30312_5_gram37_run32_eq : (box30312_5_gram37_run0.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176)) = box30312_5_gram37_run32 := by decide +kernel

private def box30312_5_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram37_run32.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a3924392))).map Grid.toRows)
private def box30312_5_gram37_run64 : Option (Grid 12) := box30312_5_gram37_run64Rows.map Grid.ofRows
private theorem box30312_5_gram37_run64_eq : (box30312_5_gram37_run32.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a3924392)) = box30312_5_gram37_run64 := by decide +kernel

private def box30312_5_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram37_run64.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8))).map Grid.toRows)
private def box30312_5_gram37_run96 : Option (Grid 12) := box30312_5_gram37_run96Rows.map Grid.ofRows
private theorem box30312_5_gram37_run96_eq : (box30312_5_gram37_run64.bind (run row30312Orientation.signs 32 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8)) = box30312_5_gram37_run96 := by decide +kernel

private def box30312_5_gram37_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram37_run96.bind (run row30312Orientation.signs 11 0x874374924372974287428732743274b9b4a943a8b4a6))).map Grid.toRows)
private def box30312_5_gram37_run128 : Option (Grid 12) := box30312_5_gram37_run128Rows.map Grid.ofRows
private theorem box30312_5_gram37_run128_eq : (box30312_5_gram37_run96.bind (run row30312Orientation.signs 11 0x874374924372974287428732743274b9b4a943a8b4a6)) = box30312_5_gram37_run128 := by decide +kernel

private theorem box30312_5_gram37_run : box30312_5_gram36_left.bind (run row30312Orientation.signs 139 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176217672a54295a9759175a265b1657165637276b154916571ba61a761975132703120b1a972a5a9759175a265b16571652165706260526571ba61a76150617651) = box30312_5_gram37_run128 :=
  run_from_eq row30312Orientation.signs 32 107 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176217672a54295a9759175a265b1657165637276b154916571ba61a761975132703120b1a972a5a9759175a265b16571652165706260526571ba61a76150617651 box30312_5_gram37_run0_eq (run_from_eq row30312Orientation.signs 32 75 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176 box30312_5_gram37_run32_eq (run_from_eq row30312Orientation.signs 32 43 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a3924392 box30312_5_gram37_run64_eq (run_from_eq row30312Orientation.signs 32 11 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8 box30312_5_gram37_run96_eq (box30312_5_gram37_run128_eq))))

def box30312_5_gram37 : Tree 12 := .close 139 0x874374924372974287428732743274b9b4a943a8b4a682a64276a4758694a38482934293a4834392967293429832743264715471a4b974b954b943a8a4b6b4a682a6427672a586947492743276b164714271b4a943a8a498427682737492a3929342743264714271ba61a7618761b1a943a898a481947492a392937274324271ba6193413120321096ba43a8317621767492a39243929372637276b1a491975131203210b1a9a49893b73176217672a5a9759175a265b1657165b372637276b165714271ba61a76174513120321074b964a9b1a93176217672a54295a9759175a265b1657165637276b154916571ba61a761975132703120b1a972a5a9759175a265b16571652165706260526571ba61a76150617651
private theorem box30312_5_gram37_checked : box30312_5_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram37_run (by decide +kernel)

private def box30312_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram36_right.bind (run row30312Orientation.signs 4 0x327070326571a761))).map Grid.toRows)
private def box30312_5_gram38_run0 : Option (Grid 12) := box30312_5_gram38_run0Rows.map Grid.ofRows
private theorem box30312_5_gram38_run0_eq : (box30312_5_gram36_right.bind (run row30312Orientation.signs 4 0x327070326571a761)) = box30312_5_gram38_run0 := by decide +kernel

private theorem box30312_5_gram38_run : box30312_5_gram36_right.bind (run row30312Orientation.signs 4 0x327070326571a761) = box30312_5_gram38_run0 :=
  box30312_5_gram38_run0_eq

private def box30312_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram38_run0 0 0 5 6 (108087180219104) false).map Grid.toRows)
private def box30312_5_gram38_left : Option (Grid 12) := box30312_5_gram38_leftRows.map Grid.ofRows
private theorem box30312_5_gram38_left_eq : splitChild? row30312Orientation.signs box30312_5_gram38_run0 0 0 5 6 (108087180219104) false = box30312_5_gram38_left := by decide +kernel

private def box30312_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram38_run0 0 0 5 6 (108087180219104) true).map Grid.toRows)
private def box30312_5_gram38_right : Option (Grid 12) := box30312_5_gram38_rightRows.map Grid.ofRows
private theorem box30312_5_gram38_right_eq : splitChild? row30312Orientation.signs box30312_5_gram38_run0 0 0 5 6 (108087180219104) true = box30312_5_gram38_right := by decide +kernel

private def box30312_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram38_left.bind (run row30312Orientation.signs 32 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a963723172ba6131203210317276b131203210b1a993b73176b372637276b1ba613270b1a972a5a97581947032ba61a7617021312072a59175a265b165716521656152))).map Grid.toRows)
private def box30312_5_gram39_run0 : Option (Grid 12) := box30312_5_gram39_run0Rows.map Grid.ofRows
private theorem box30312_5_gram39_run0_eq : (box30312_5_gram38_left.bind (run row30312Orientation.signs 32 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a963723172ba6131203210317276b131203210b1a993b73176b372637276b1ba613270b1a972a5a97581947032ba61a7617021312072a59175a265b165716521656152)) = box30312_5_gram39_run0 := by decide +kernel

private def box30312_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram39_run0.bind (run row30312Orientation.signs 32 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a96372))).map Grid.toRows)
private def box30312_5_gram39_run32 : Option (Grid 12) := box30312_5_gram39_run32Rows.map Grid.ofRows
private theorem box30312_5_gram39_run32_eq : (box30312_5_gram39_run0.bind (run row30312Orientation.signs 32 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a96372)) = box30312_5_gram39_run32 := by decide +kernel

private theorem box30312_5_gram39_run : box30312_5_gram38_left.bind (run row30312Orientation.signs 64 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a963723172ba6131203210317276b131203210b1a993b73176b372637276b1ba613270b1a972a5a97581947032ba61a7617021312072a59175a265b165716521656152) = box30312_5_gram39_run32 :=
  run_from_eq row30312Orientation.signs 32 32 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a963723172ba6131203210317276b131203210b1a993b73176b372637276b1ba613270b1a972a5a97581947032ba61a7617021312072a59175a265b165716521656152 box30312_5_gram39_run0_eq (box30312_5_gram39_run32_eq)

def box30312_5_gram39 : Tree 12 := .close 64 0x61a881a68194918498328631321082a681a681949372637231729832936186313120321082a681a693726372317276b186313120321096ba81bab8a9b1a963723172ba6131203210317276b131203210b1a993b73176b372637276b1ba613270b1a972a5a97581947032ba61a7617021312072a59175a265b165716521656152
private theorem box30312_5_gram39_checked : box30312_5_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram39_run (by decide +kernel)

private def box30312_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram38_right.bind (run row30312Orientation.signs 8 0x7621217672a56175a265716561527651))).map Grid.toRows)
private def box30312_5_gram40_run0 : Option (Grid 12) := box30312_5_gram40_run0Rows.map Grid.ofRows
private theorem box30312_5_gram40_run0_eq : (box30312_5_gram38_right.bind (run row30312Orientation.signs 8 0x7621217672a56175a265716561527651)) = box30312_5_gram40_run0 := by decide +kernel

private theorem box30312_5_gram40_run : box30312_5_gram38_right.bind (run row30312Orientation.signs 8 0x7621217672a56175a265716561527651) = box30312_5_gram40_run0 :=
  box30312_5_gram40_run0_eq

def box30312_5_gram40 : Tree 12 := .close 8 0x7621217672a56175a265716561527651
private theorem box30312_5_gram40_checked : box30312_5_gram40.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram40_run (by decide +kernel)

def box30312_5_gram38 : Tree 12 := .split 4 0x327070326571a761 5 6 (108087180219104) box30312_5_gram39 box30312_5_gram40
private theorem box30312_5_gram38_checked : box30312_5_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram38_run box30312_5_gram38_left_eq box30312_5_gram38_right_eq box30312_5_gram39_checked box30312_5_gram40_checked

def box30312_5_gram36 : Tree 12 := .split 2 0xb1a5b195 1 6 (11155324031027) box30312_5_gram37 box30312_5_gram38
private theorem box30312_5_gram36_checked : box30312_5_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram36_run box30312_5_gram36_left_eq box30312_5_gram36_right_eq box30312_5_gram37_checked box30312_5_gram38_checked

private def box30312_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram35_right.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5a1b5b1a591a521757492b372703276b14271ba61425174b954b9b4a9b597b29721a6b27697b572a5b1a5a295a97576b1ba61b597a7b597b5b1a5b59797b5b175))).map Grid.toRows)
private def box30312_5_gram41_run0 : Option (Grid 12) := box30312_5_gram41_run0Rows.map Grid.ofRows
private theorem box30312_5_gram41_run0_eq : (box30312_5_gram35_right.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5a1b5b1a591a521757492b372703276b14271ba61425174b954b9b4a9b597b29721a6b27697b572a5b1a5a295a97576b1ba61b597a7b597b5b1a5b59797b5b175)) = box30312_5_gram41_run0 := by decide +kernel

private def box30312_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram41_run0.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5))).map Grid.toRows)
private def box30312_5_gram41_run32 : Option (Grid 12) := box30312_5_gram41_run32Rows.map Grid.ofRows
private theorem box30312_5_gram41_run32_eq : (box30312_5_gram41_run0.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5)) = box30312_5_gram41_run32 := by decide +kernel

private def box30312_5_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram41_run32.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392))).map Grid.toRows)
private def box30312_5_gram41_run64 : Option (Grid 12) := box30312_5_gram41_run64Rows.map Grid.ofRows
private theorem box30312_5_gram41_run64_eq : (box30312_5_gram41_run32.bind (run row30312Orientation.signs 32 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392)) = box30312_5_gram41_run64 := by decide +kernel

private def box30312_5_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram41_run64.bind (run row30312Orientation.signs 3 0x3120321032a9))).map Grid.toRows)
private def box30312_5_gram41_run96 : Option (Grid 12) := box30312_5_gram41_run96Rows.map Grid.ofRows
private theorem box30312_5_gram41_run96_eq : (box30312_5_gram41_run64.bind (run row30312Orientation.signs 3 0x3120321032a9)) = box30312_5_gram41_run96 := by decide +kernel

private theorem box30312_5_gram41_run : box30312_5_gram35_right.bind (run row30312Orientation.signs 99 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5a1b5b1a591a521757492b372703276b14271ba61425174b954b9b4a9b597b29721a6b27697b572a5b1a5a295a97576b1ba61b597a7b597b5b1a5b59797b5b175) = box30312_5_gram41_run96 :=
  run_from_eq row30312Orientation.signs 32 67 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5a1b5b1a591a521757492b372703276b14271ba61425174b954b9b4a9b597b29721a6b27697b572a5b1a5a295a97576b1ba61b597a7b597b5b1a5b59797b5b175 box30312_5_gram41_run0_eq (run_from_eq row30312Orientation.signs 32 35 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5 box30312_5_gram41_run32_eq (run_from_eq row30312Orientation.signs 32 3 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392 box30312_5_gram41_run64_eq (box30312_5_gram41_run96_eq)))

def box30312_5_gram41 : Tree 12 := .close 99 0x3120321032a931a993a8a398a2b5219598a4a384a492a392439293724271ba61321043a8a49892b7a2b6b276317697b572b521a57195a975617598a476b265b2a4927492a392637242713120321092b7b597b297b2763176a7b597b5a2b572b5a1b591a521a5a2957195a975637276b1ba613270312093b7b597b297b276a7b597b5a2b572b5a1b5b1a591a521757492b372703276b14271ba61425174b954b9b4a9b597b29721a6b27697b572a5b1a5a295a97576b1ba61b597a7b597b5b1a5b59797b5b175
private theorem box30312_5_gram41_checked : box30312_5_gram41.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram41_run (by decide +kernel)

def box30312_5_gram35 : Tree 12 := .split 5 0x3270607272a5a7616175 5 11 (-65738790323292) box30312_5_gram36 box30312_5_gram41
private theorem box30312_5_gram35_checked : box30312_5_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram35_run box30312_5_gram35_left_eq box30312_5_gram35_right_eq box30312_5_gram36_checked box30312_5_gram41_checked

def box30312_5_gram13 : Tree 12 := .split 0 0x0 5 6 (80192514370582) box30312_5_gram14 box30312_5_gram35
theorem box30312_5_gram13_checked : box30312_5_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram13_run box30312_5_gram13_left_eq box30312_5_gram13_right_eq box30312_5_gram14_checked box30312_5_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
