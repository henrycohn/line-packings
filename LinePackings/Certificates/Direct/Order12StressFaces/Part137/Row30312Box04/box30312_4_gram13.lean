module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

/-! # Gram checks for row 30312 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_4_gram13_run : box30312_4_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_4_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_4_gram3_right

private def box30312_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram3_right 0 0 5 6 (79504294932689) false).map Grid.toRows)
private def box30312_4_gram13_left : Option (Grid 12) := box30312_4_gram13_leftRows.map Grid.ofRows
private theorem box30312_4_gram13_left_eq : splitChild? row30312Orientation.signs box30312_4_gram3_right 0 0 5 6 (79504294932689) false = box30312_4_gram13_left := by decide +kernel

private def box30312_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram3_right 0 0 5 6 (79504294932689) true).map Grid.toRows)
private def box30312_4_gram13_right : Option (Grid 12) := box30312_4_gram13_rightRows.map Grid.ofRows
private theorem box30312_4_gram13_right_eq : splitChild? row30312Orientation.signs box30312_4_gram3_right 0 0 5 6 (79504294932689) true = box30312_4_gram13_right := by decide +kernel

private theorem box30312_4_gram14_run : box30312_4_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_4_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_4_gram13_left

private def box30312_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram13_left 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box30312_4_gram14_left : Option (Grid 12) := box30312_4_gram14_leftRows.map Grid.ofRows
private theorem box30312_4_gram14_left_eq : splitChild? row30312Orientation.signs box30312_4_gram13_left 0 0 5 11 (-64837470614227) false = box30312_4_gram14_left := by decide +kernel

private def box30312_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram13_left 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box30312_4_gram14_right : Option (Grid 12) := box30312_4_gram14_rightRows.map Grid.ofRows
private theorem box30312_4_gram14_right_eq : splitChild? row30312Orientation.signs box30312_4_gram13_left 0 0 5 11 (-64837470614227) true = box30312_4_gram14_right := by decide +kernel

private def box30312_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_4_gram15_run0 : Option (Grid 12) := box30312_4_gram15_run0Rows.map Grid.ofRows
private theorem box30312_4_gram15_run0_eq : (box30312_4_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_4_gram15_run0 := by decide +kernel

private theorem box30312_4_gram15_run : box30312_4_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_4_gram15_run0 :=
  box30312_4_gram15_run0_eq

private def box30312_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram15_run0 0 0 1 6 (3114325148536) false).map Grid.toRows)
private def box30312_4_gram15_left : Option (Grid 12) := box30312_4_gram15_leftRows.map Grid.ofRows
private theorem box30312_4_gram15_left_eq : splitChild? row30312Orientation.signs box30312_4_gram15_run0 0 0 1 6 (3114325148536) false = box30312_4_gram15_left := by decide +kernel

private def box30312_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram15_run0 0 0 1 6 (3114325148536) true).map Grid.toRows)
private def box30312_4_gram15_right : Option (Grid 12) := box30312_4_gram15_rightRows.map Grid.ofRows
private theorem box30312_4_gram15_right_eq : splitChild? row30312Orientation.signs box30312_4_gram15_run0 0 0 1 6 (3114325148536) true = box30312_4_gram15_right := by decide +kernel

private theorem box30312_4_gram16_run : box30312_4_gram15_left.bind (run row30312Orientation.signs 0 0x0) = box30312_4_gram15_left :=
  run_from_zero row30312Orientation.signs 0 box30312_4_gram15_left

private def box30312_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram15_left 0 0 5 6 (49476018648513) false).map Grid.toRows)
private def box30312_4_gram16_left : Option (Grid 12) := box30312_4_gram16_leftRows.map Grid.ofRows
private theorem box30312_4_gram16_left_eq : splitChild? row30312Orientation.signs box30312_4_gram15_left 0 0 5 6 (49476018648513) false = box30312_4_gram16_left := by decide +kernel

private def box30312_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram15_left 0 0 5 6 (49476018648513) true).map Grid.toRows)
private def box30312_4_gram16_right : Option (Grid 12) := box30312_4_gram16_rightRows.map Grid.ofRows
private theorem box30312_4_gram16_right_eq : splitChild? row30312Orientation.signs box30312_4_gram15_left 0 0 5 6 (49476018648513) true = box30312_4_gram16_right := by decide +kernel

private def box30312_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_4_gram17_run0 : Option (Grid 12) := box30312_4_gram17_run0Rows.map Grid.ofRows
private theorem box30312_4_gram17_run0_eq : (box30312_4_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_4_gram17_run0 := by decide +kernel

private theorem box30312_4_gram17_run : box30312_4_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_4_gram17_run0 :=
  box30312_4_gram17_run0_eq

def box30312_4_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_4_gram17_checked : box30312_4_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram17_run (by decide +kernel)

private def box30312_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165))).map Grid.toRows)
private def box30312_4_gram18_run0 : Option (Grid 12) := box30312_4_gram18_run0Rows.map Grid.ofRows
private theorem box30312_4_gram18_run0_eq : (box30312_4_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165)) = box30312_4_gram18_run0 := by decide +kernel

private theorem box30312_4_gram18_run : box30312_4_gram16_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165) = box30312_4_gram18_run0 :=
  box30312_4_gram18_run0_eq

private def box30312_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram18_run0 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box30312_4_gram18_left : Option (Grid 12) := box30312_4_gram18_leftRows.map Grid.ofRows
private theorem box30312_4_gram18_left_eq : splitChild? row30312Orientation.signs box30312_4_gram18_run0 0 0 5 11 (-88303735957386) false = box30312_4_gram18_left := by decide +kernel

private def box30312_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram18_run0 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box30312_4_gram18_right : Option (Grid 12) := box30312_4_gram18_rightRows.map Grid.ofRows
private theorem box30312_4_gram18_right_eq : splitChild? row30312Orientation.signs box30312_4_gram18_run0 0 0 5 11 (-88303735957386) true = box30312_4_gram18_right := by decide +kernel

private def box30312_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_4_gram19_run0 : Option (Grid 12) := box30312_4_gram19_run0Rows.map Grid.ofRows
private theorem box30312_4_gram19_run0_eq : (box30312_4_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195)) = box30312_4_gram19_run0 := by decide +kernel

private theorem box30312_4_gram19_run : box30312_4_gram18_left.bind (run row30312Orientation.signs 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195) = box30312_4_gram19_run0 :=
  box30312_4_gram19_run0_eq

def box30312_4_gram19 : Tree 12 := .close 30 0x918498728732321082a982a6317672a5a9756372a7b176b198413120321081bab8a986a931b721a57195a9758194ba61965197b5a1b591b5b1a5b195
private theorem box30312_4_gram19_checked : box30312_4_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram19_run (by decide +kernel)

private def box30312_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram18_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195))).map Grid.toRows)
private def box30312_4_gram20_run0 : Option (Grid 12) := box30312_4_gram20_run0Rows.map Grid.ofRows
private theorem box30312_4_gram20_run0_eq : (box30312_4_gram18_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195)) = box30312_4_gram20_run0 := by decide +kernel

private theorem box30312_4_gram20_run : box30312_4_gram18_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195) = box30312_4_gram20_run0 :=
  box30312_4_gram20_run0_eq

private def box30312_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram20_run0 0 0 1 6 (-16404746352542) false).map Grid.toRows)
private def box30312_4_gram20_left : Option (Grid 12) := box30312_4_gram20_leftRows.map Grid.ofRows
private theorem box30312_4_gram20_left_eq : splitChild? row30312Orientation.signs box30312_4_gram20_run0 0 0 1 6 (-16404746352542) false = box30312_4_gram20_left := by decide +kernel

private def box30312_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram20_run0 0 0 1 6 (-16404746352542) true).map Grid.toRows)
private def box30312_4_gram20_right : Option (Grid 12) := box30312_4_gram20_rightRows.map Grid.ofRows
private theorem box30312_4_gram20_right_eq : splitChild? row30312Orientation.signs box30312_4_gram20_run0 0 0 1 6 (-16404746352542) true = box30312_4_gram20_right := by decide +kernel

private def box30312_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram20_left.bind (run row30312Orientation.signs 7 0xb372b2a58194ba619175b1657165))).map Grid.toRows)
private def box30312_4_gram21_run0 : Option (Grid 12) := box30312_4_gram21_run0Rows.map Grid.ofRows
private theorem box30312_4_gram21_run0_eq : (box30312_4_gram20_left.bind (run row30312Orientation.signs 7 0xb372b2a58194ba619175b1657165)) = box30312_4_gram21_run0 := by decide +kernel

private theorem box30312_4_gram21_run : box30312_4_gram20_left.bind (run row30312Orientation.signs 7 0xb372b2a58194ba619175b1657165) = box30312_4_gram21_run0 :=
  box30312_4_gram21_run0_eq

private def box30312_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram21_run0 0 0 5 6 (64490156790601) false).map Grid.toRows)
private def box30312_4_gram21_left : Option (Grid 12) := box30312_4_gram21_leftRows.map Grid.ofRows
private theorem box30312_4_gram21_left_eq : splitChild? row30312Orientation.signs box30312_4_gram21_run0 0 0 5 6 (64490156790601) false = box30312_4_gram21_left := by decide +kernel

private def box30312_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram21_run0 0 0 5 6 (64490156790601) true).map Grid.toRows)
private def box30312_4_gram21_right : Option (Grid 12) := box30312_4_gram21_rightRows.map Grid.ofRows
private theorem box30312_4_gram21_right_eq : splitChild? row30312Orientation.signs box30312_4_gram21_run0 0 0 5 6 (64490156790601) true = box30312_4_gram21_right := by decide +kernel

private def box30312_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram21_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265))).map Grid.toRows)
private def box30312_4_gram22_run0 : Option (Grid 12) := box30312_4_gram22_run0Rows.map Grid.ofRows
private theorem box30312_4_gram22_run0_eq : (box30312_4_gram21_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265)) = box30312_4_gram22_run0 := by decide +kernel

private theorem box30312_4_gram22_run : box30312_4_gram21_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265) = box30312_4_gram22_run0 :=
  box30312_4_gram22_run0_eq

def box30312_4_gram22 : Tree 12 := .close 4 0xa652a2b6b265a265
private theorem box30312_4_gram22_checked : box30312_4_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram22_run (by decide +kernel)

private def box30312_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram21_right.bind (run row30312Orientation.signs 32 0x9184987287328231321081bab8a982a992b621b6b2a6317672a58194637276b1ba6198413120321096ba81bab8a931b7a2b696b572a5a9759175ba65a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_4_gram23_run0 : Option (Grid 12) := box30312_4_gram23_run0Rows.map Grid.ofRows
private theorem box30312_4_gram23_run0_eq : (box30312_4_gram21_right.bind (run row30312Orientation.signs 32 0x9184987287328231321081bab8a982a992b621b6b2a6317672a58194637276b1ba6198413120321096ba81bab8a931b7a2b696b572a5a9759175ba65a765b265a265b165a16571652165)) = box30312_4_gram23_run0 := by decide +kernel

private def box30312_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram23_run0.bind (run row30312Orientation.signs 5 0x91849872873282313210))).map Grid.toRows)
private def box30312_4_gram23_run32 : Option (Grid 12) := box30312_4_gram23_run32Rows.map Grid.ofRows
private theorem box30312_4_gram23_run32_eq : (box30312_4_gram23_run0.bind (run row30312Orientation.signs 5 0x91849872873282313210)) = box30312_4_gram23_run32 := by decide +kernel

private theorem box30312_4_gram23_run : box30312_4_gram21_right.bind (run row30312Orientation.signs 37 0x9184987287328231321081bab8a982a992b621b6b2a6317672a58194637276b1ba6198413120321096ba81bab8a931b7a2b696b572a5a9759175ba65a765b265a265b165a16571652165) = box30312_4_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 5 0x9184987287328231321081bab8a982a992b621b6b2a6317672a58194637276b1ba6198413120321096ba81bab8a931b7a2b696b572a5a9759175ba65a765b265a265b165a16571652165 box30312_4_gram23_run0_eq (box30312_4_gram23_run32_eq)

def box30312_4_gram23 : Tree 12 := .close 37 0x9184987287328231321081bab8a982a992b621b6b2a6317672a58194637276b1ba6198413120321096ba81bab8a931b7a2b696b572a5a9759175ba65a765b265a265b165a16571652165
private theorem box30312_4_gram23_checked : box30312_4_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram23_run (by decide +kernel)

def box30312_4_gram21 : Tree 12 := .split 7 0xb372b2a58194ba619175b1657165 5 6 (64490156790601) box30312_4_gram22 box30312_4_gram23
private theorem box30312_4_gram21_checked : box30312_4_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram21_run box30312_4_gram21_left_eq box30312_4_gram21_right_eq box30312_4_gram22_checked box30312_4_gram23_checked

private def box30312_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram20_right.bind (run row30312Orientation.signs 21 0x3176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761))).map Grid.toRows)
private def box30312_4_gram24_run0 : Option (Grid 12) := box30312_4_gram24_run0Rows.map Grid.ofRows
private theorem box30312_4_gram24_run0_eq : (box30312_4_gram20_right.bind (run row30312Orientation.signs 21 0x3176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761)) = box30312_4_gram24_run0 := by decide +kernel

private theorem box30312_4_gram24_run : box30312_4_gram20_right.bind (run row30312Orientation.signs 21 0x3176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761) = box30312_4_gram24_run0 :=
  box30312_4_gram24_run0_eq

private def box30312_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram24_run0 0 0 5 6 (64490156790601) false).map Grid.toRows)
private def box30312_4_gram24_left : Option (Grid 12) := box30312_4_gram24_leftRows.map Grid.ofRows
private theorem box30312_4_gram24_left_eq : splitChild? row30312Orientation.signs box30312_4_gram24_run0 0 0 5 6 (64490156790601) false = box30312_4_gram24_left := by decide +kernel

private def box30312_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram24_run0 0 0 5 6 (64490156790601) true).map Grid.toRows)
private def box30312_4_gram24_right : Option (Grid 12) := box30312_4_gram24_rightRows.map Grid.ofRows
private theorem box30312_4_gram24_right_eq : splitChild? row30312Orientation.signs box30312_4_gram24_run0 0 0 5 6 (64490156790601) true = box30312_4_gram24_right := by decide +kernel

private def box30312_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram24_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265))).map Grid.toRows)
private def box30312_4_gram25_run0 : Option (Grid 12) := box30312_4_gram25_run0Rows.map Grid.ofRows
private theorem box30312_4_gram25_run0_eq : (box30312_4_gram24_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265)) = box30312_4_gram25_run0 := by decide +kernel

private theorem box30312_4_gram25_run : box30312_4_gram24_left.bind (run row30312Orientation.signs 4 0xa652a2b6b265a265) = box30312_4_gram25_run0 :=
  box30312_4_gram25_run0_eq

def box30312_4_gram25 : Tree 12 := .close 4 0xa652a2b6b265a265
private theorem box30312_4_gram25_checked : box30312_4_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram25_run (by decide +kernel)

private def box30312_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram24_right.bind (run row30312Orientation.signs 32 0x8176719581949184983287329841321081bab8a9b8a682a6317672a598a481949372637276b1a491ba6193618631312081bab8a9a2b692b6b2a696b572a5a9759175a765b265b16571652165))).map Grid.toRows)
private def box30312_4_gram26_run0 : Option (Grid 12) := box30312_4_gram26_run0Rows.map Grid.ofRows
private theorem box30312_4_gram26_run0_eq : (box30312_4_gram24_right.bind (run row30312Orientation.signs 32 0x8176719581949184983287329841321081bab8a9b8a682a6317672a598a481949372637276b1a491ba6193618631312081bab8a9a2b692b6b2a696b572a5a9759175a765b265b16571652165)) = box30312_4_gram26_run0 := by decide +kernel

private def box30312_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram26_run0.bind (run row30312Orientation.signs 6 0x817671958194918498328732))).map Grid.toRows)
private def box30312_4_gram26_run32 : Option (Grid 12) := box30312_4_gram26_run32Rows.map Grid.ofRows
private theorem box30312_4_gram26_run32_eq : (box30312_4_gram26_run0.bind (run row30312Orientation.signs 6 0x817671958194918498328732)) = box30312_4_gram26_run32 := by decide +kernel

private theorem box30312_4_gram26_run : box30312_4_gram24_right.bind (run row30312Orientation.signs 38 0x8176719581949184983287329841321081bab8a9b8a682a6317672a598a481949372637276b1a491ba6193618631312081bab8a9a2b692b6b2a696b572a5a9759175a765b265b16571652165) = box30312_4_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 6 0x8176719581949184983287329841321081bab8a9b8a682a6317672a598a481949372637276b1a491ba6193618631312081bab8a9a2b692b6b2a696b572a5a9759175a765b265b16571652165 box30312_4_gram26_run0_eq (box30312_4_gram26_run32_eq)

def box30312_4_gram26 : Tree 12 := .close 38 0x8176719581949184983287329841321081bab8a9b8a682a6317672a598a481949372637276b1a491ba6193618631312081bab8a9a2b692b6b2a696b572a5a9759175a765b265b16571652165
private theorem box30312_4_gram26_checked : box30312_4_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram26_run (by decide +kernel)

def box30312_4_gram24 : Tree 12 := .split 21 0x3176637232103176637232103176819463723210917631766372312096ba21a672a5a97576b1ba61a761 5 6 (64490156790601) box30312_4_gram25 box30312_4_gram26
private theorem box30312_4_gram24_checked : box30312_4_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram24_run box30312_4_gram24_left_eq box30312_4_gram24_right_eq box30312_4_gram25_checked box30312_4_gram26_checked

def box30312_4_gram20 : Tree 12 := .split 6 0x327082a686a996a197b5b195 1 6 (-16404746352542) box30312_4_gram21 box30312_4_gram24
private theorem box30312_4_gram20_checked : box30312_4_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram20_run box30312_4_gram20_left_eq box30312_4_gram20_right_eq box30312_4_gram21_checked box30312_4_gram24_checked

def box30312_4_gram18 : Tree 12 := .split 6 0xb372b2a9ba61a265b1657165 5 11 (-88303735957386) box30312_4_gram19 box30312_4_gram20
private theorem box30312_4_gram18_checked : box30312_4_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram18_run box30312_4_gram18_left_eq box30312_4_gram18_right_eq box30312_4_gram19_checked box30312_4_gram20_checked

def box30312_4_gram16 : Tree 12 := .split 0 0x0 5 6 (49476018648513) box30312_4_gram17 box30312_4_gram18
private theorem box30312_4_gram16_checked : box30312_4_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram16_run box30312_4_gram16_left_eq box30312_4_gram16_right_eq box30312_4_gram17_checked box30312_4_gram18_checked

private def box30312_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram15_right.bind (run row30312Orientation.signs 15 0x3270703232707032327070323270b372702121a672a5a975a26565a1a761))).map Grid.toRows)
private def box30312_4_gram27_run0 : Option (Grid 12) := box30312_4_gram27_run0Rows.map Grid.ofRows
private theorem box30312_4_gram27_run0_eq : (box30312_4_gram15_right.bind (run row30312Orientation.signs 15 0x3270703232707032327070323270b372702121a672a5a975a26565a1a761)) = box30312_4_gram27_run0 := by decide +kernel

private theorem box30312_4_gram27_run : box30312_4_gram15_right.bind (run row30312Orientation.signs 15 0x3270703232707032327070323270b372702121a672a5a975a26565a1a761) = box30312_4_gram27_run0 :=
  box30312_4_gram27_run0_eq

private def box30312_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram27_run0 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box30312_4_gram27_left : Option (Grid 12) := box30312_4_gram27_leftRows.map Grid.ofRows
private theorem box30312_4_gram27_left_eq : splitChild? row30312Orientation.signs box30312_4_gram27_run0 0 0 5 11 (-88303735957386) false = box30312_4_gram27_left := by decide +kernel

private def box30312_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram27_run0 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box30312_4_gram27_right : Option (Grid 12) := box30312_4_gram27_rightRows.map Grid.ofRows
private theorem box30312_4_gram27_right_eq : splitChild? row30312Orientation.signs box30312_4_gram27_run0 0 0 5 11 (-88303735957386) true = box30312_4_gram27_right := by decide +kernel

private def box30312_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram27_left.bind (run row30312Orientation.signs 32 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a392439293726372a7b176b1a4b1427142513120321042ba74b954b9b4a9a498b27631767195a97598a4637276b1a491ba61a7614251312093b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_4_gram28_run0 : Option (Grid 12) := box30312_4_gram28_run0Rows.map Grid.ofRows
private theorem box30312_4_gram28_run0_eq : (box30312_4_gram27_left.bind (run row30312Orientation.signs 32 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a392439293726372a7b176b1a4b1427142513120321042ba74b954b9b4a9a498b27631767195a97598a4637276b1a491ba61a7614251312093b721a697b5a1b591b5b1a5b195)) = box30312_4_gram28_run0 := by decide +kernel

private def box30312_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram28_run0.bind (run row30312Orientation.signs 21 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a39243929372))).map Grid.toRows)
private def box30312_4_gram28_run32 : Option (Grid 12) := box30312_4_gram28_run32Rows.map Grid.ofRows
private theorem box30312_4_gram28_run32_eq : (box30312_4_gram28_run0.bind (run row30312Orientation.signs 21 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a39243929372)) = box30312_4_gram28_run32 := by decide +kernel

private theorem box30312_4_gram28_run : box30312_4_gram27_left.bind (run row30312Orientation.signs 53 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a392439293726372a7b176b1a4b1427142513120321042ba74b954b9b4a9a498b27631767195a97598a4637276b1a491ba61a7614251312093b721a697b5a1b591b5b1a5b195) = box30312_4_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 21 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a392439293726372a7b176b1a4b1427142513120321042ba74b954b9b4a9a498b27631767195a97598a4637276b1a491ba61a7614251312093b721a697b5a1b591b5b1a5b195 box30312_4_gram28_run0_eq (box30312_4_gram28_run32_eq)

def box30312_4_gram28 : Tree 12 := .close 53 0x91434392937293429732934142313120321042bab4a943a8a498b276317672a5a97598a4a392439293726372a7b176b1a4b1427142513120321042ba74b954b9b4a9a498b27631767195a97598a4637276b1a491ba61a7614251312093b721a697b5a1b591b5b1a5b195
private theorem box30312_4_gram28_checked : box30312_4_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram28_run (by decide +kernel)

private def box30312_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram27_right.bind (run row30312Orientation.signs 3 0x76b1ba6197b5))).map Grid.toRows)
private def box30312_4_gram29_run0 : Option (Grid 12) := box30312_4_gram29_run0Rows.map Grid.ofRows
private theorem box30312_4_gram29_run0_eq : (box30312_4_gram27_right.bind (run row30312Orientation.signs 3 0x76b1ba6197b5)) = box30312_4_gram29_run0 := by decide +kernel

private theorem box30312_4_gram29_run : box30312_4_gram27_right.bind (run row30312Orientation.signs 3 0x76b1ba6197b5) = box30312_4_gram29_run0 :=
  box30312_4_gram29_run0_eq

private def box30312_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram29_run0 0 0 5 6 (58000568420151) false).map Grid.toRows)
private def box30312_4_gram29_left : Option (Grid 12) := box30312_4_gram29_leftRows.map Grid.ofRows
private theorem box30312_4_gram29_left_eq : splitChild? row30312Orientation.signs box30312_4_gram29_run0 0 0 5 6 (58000568420151) false = box30312_4_gram29_left := by decide +kernel

private def box30312_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram29_run0 0 0 5 6 (58000568420151) true).map Grid.toRows)
private def box30312_4_gram29_right : Option (Grid 12) := box30312_4_gram29_rightRows.map Grid.ofRows
private theorem box30312_4_gram29_right_eq : splitChild? row30312Orientation.signs box30312_4_gram29_run0 0 0 5 6 (58000568420151) true = box30312_4_gram29_right := by decide +kernel

private def box30312_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_4_gram30_run0 : Option (Grid 12) := box30312_4_gram30_run0Rows.map Grid.ofRows
private theorem box30312_4_gram30_run0_eq : (box30312_4_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_4_gram30_run0 := by decide +kernel

private theorem box30312_4_gram30_run : box30312_4_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_4_gram30_run0 :=
  box30312_4_gram30_run0_eq

def box30312_4_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_4_gram30_checked : box30312_4_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram30_run (by decide +kernel)

private def box30312_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram29_right.bind (run row30312Orientation.signs 32 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392937231724271312032103172312032103176749263724271312032103176749263724271327093b77021312074b9b4a942a976b572a5a975a765a26521656152))).map Grid.toRows)
private def box30312_4_gram31_run0 : Option (Grid 12) := box30312_4_gram31_run0Rows.map Grid.ofRows
private theorem box30312_4_gram31_run0_eq : (box30312_4_gram29_right.bind (run row30312Orientation.signs 32 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392937231724271312032103172312032103176749263724271312032103176749263724271327093b77021312074b9b4a942a976b572a5a975a765a26521656152)) = box30312_4_gram31_run0 := by decide +kernel

private def box30312_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram31_run0.bind (run row30312Orientation.signs 32 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392))).map Grid.toRows)
private def box30312_4_gram31_run32 : Option (Grid 12) := box30312_4_gram31_run32Rows.map Grid.ofRows
private theorem box30312_4_gram31_run32_eq : (box30312_4_gram31_run0.bind (run row30312Orientation.signs 32 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392)) = box30312_4_gram31_run32 := by decide +kernel

private def box30312_4_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram31_run32.bind (run row30312Orientation.signs 11 0x934242a943a8a3844293a483a492a392439293724271))).map Grid.toRows)
private def box30312_4_gram31_run64 : Option (Grid 12) := box30312_4_gram31_run64Rows.map Grid.ofRows
private theorem box30312_4_gram31_run64_eq : (box30312_4_gram31_run32.bind (run row30312Orientation.signs 11 0x934242a943a8a3844293a483a492a392439293724271)) = box30312_4_gram31_run64 := by decide +kernel

private theorem box30312_4_gram31_run : box30312_4_gram29_right.bind (run row30312Orientation.signs 75 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392937231724271312032103172312032103176749263724271312032103176749263724271327093b77021312074b9b4a942a976b572a5a975a765a26521656152) = box30312_4_gram31_run64 :=
  run_from_eq row30312Orientation.signs 32 43 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392937231724271312032103172312032103176749263724271312032103176749263724271327093b77021312074b9b4a942a976b572a5a975a765a26521656152 box30312_4_gram31_run0_eq (run_from_eq row30312Orientation.signs 32 11 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392 box30312_4_gram31_run32_eq (box30312_4_gram31_run64_eq))

def box30312_4_gram31 : Tree 12 := .close 75 0x934242a943a8a3844293a483a492a392439293724271321043a8a4927492a39293723172934274324271321043a8a4927492a39293723172743242713120321043a8a39293723172743242713120321043a87492a392937231724271312032103172312032103176749263724271312032103176749263724271327093b77021312074b9b4a942a976b572a5a975a765a26521656152
private theorem box30312_4_gram31_checked : box30312_4_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram31_run (by decide +kernel)

def box30312_4_gram29 : Tree 12 := .split 3 0x76b1ba6197b5 5 6 (58000568420151) box30312_4_gram30 box30312_4_gram31
private theorem box30312_4_gram29_checked : box30312_4_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram29_run box30312_4_gram29_left_eq box30312_4_gram29_right_eq box30312_4_gram30_checked box30312_4_gram31_checked

def box30312_4_gram27 : Tree 12 := .split 15 0x3270703232707032327070323270b372702121a672a5a975a26565a1a761 5 11 (-88303735957386) box30312_4_gram28 box30312_4_gram29
private theorem box30312_4_gram27_checked : box30312_4_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram27_run box30312_4_gram27_left_eq box30312_4_gram27_right_eq box30312_4_gram28_checked box30312_4_gram29_checked

def box30312_4_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (3114325148536) box30312_4_gram16 box30312_4_gram27
private theorem box30312_4_gram15_checked : box30312_4_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram15_run box30312_4_gram15_left_eq box30312_4_gram15_right_eq box30312_4_gram16_checked box30312_4_gram27_checked

private def box30312_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram14_right.bind (run row30312Orientation.signs 19 0x65b265b996b7b597b297b27697b596b576b572a5967565b7a7b576b576a1b59797b5b59797b5))).map Grid.toRows)
private def box30312_4_gram32_run0 : Option (Grid 12) := box30312_4_gram32_run0Rows.map Grid.ofRows
private theorem box30312_4_gram32_run0_eq : (box30312_4_gram14_right.bind (run row30312Orientation.signs 19 0x65b265b996b7b597b297b27697b596b576b572a5967565b7a7b576b576a1b59797b5b59797b5)) = box30312_4_gram32_run0 := by decide +kernel

private theorem box30312_4_gram32_run : box30312_4_gram14_right.bind (run row30312Orientation.signs 19 0x65b265b996b7b597b297b27697b596b576b572a5967565b7a7b576b576a1b59797b5b59797b5) = box30312_4_gram32_run0 :=
  box30312_4_gram32_run0_eq

def box30312_4_gram32 : Tree 12 := .close 19 0x65b265b996b7b597b297b27697b596b576b572a5967565b7a7b576b576a1b59797b5b59797b5
private theorem box30312_4_gram32_checked : box30312_4_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram32_run (by decide +kernel)

def box30312_4_gram14 : Tree 12 := .split 0 0x0 5 11 (-64837470614227) box30312_4_gram15 box30312_4_gram32
private theorem box30312_4_gram14_checked : box30312_4_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram14_run box30312_4_gram14_left_eq box30312_4_gram14_right_eq box30312_4_gram15_checked box30312_4_gram32_checked

private def box30312_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram13_right.bind (run row30312Orientation.signs 1 0x6175))).map Grid.toRows)
private def box30312_4_gram33_run0 : Option (Grid 12) := box30312_4_gram33_run0Rows.map Grid.ofRows
private theorem box30312_4_gram33_run0_eq : (box30312_4_gram13_right.bind (run row30312Orientation.signs 1 0x6175)) = box30312_4_gram33_run0 := by decide +kernel

private theorem box30312_4_gram33_run : box30312_4_gram13_right.bind (run row30312Orientation.signs 1 0x6175) = box30312_4_gram33_run0 :=
  box30312_4_gram33_run0_eq

private def box30312_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram33_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box30312_4_gram33_left : Option (Grid 12) := box30312_4_gram33_leftRows.map Grid.ofRows
private theorem box30312_4_gram33_left_eq : splitChild? row30312Orientation.signs box30312_4_gram33_run0 0 0 5 11 (-64837470614227) false = box30312_4_gram33_left := by decide +kernel

private def box30312_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram33_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box30312_4_gram33_right : Option (Grid 12) := box30312_4_gram33_rightRows.map Grid.ofRows
private theorem box30312_4_gram33_right_eq : splitChild? row30312Orientation.signs box30312_4_gram33_run0 0 0 5 11 (-64837470614227) true = box30312_4_gram33_right := by decide +kernel

private def box30312_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram33_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_4_gram34_run0 : Option (Grid 12) := box30312_4_gram34_run0Rows.map Grid.ofRows
private theorem box30312_4_gram34_run0_eq : (box30312_4_gram33_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_4_gram34_run0 := by decide +kernel

private theorem box30312_4_gram34_run : box30312_4_gram33_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_4_gram34_run0 :=
  box30312_4_gram34_run0_eq

private def box30312_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram34_run0 0 0 1 6 (9123182465837) false).map Grid.toRows)
private def box30312_4_gram34_left : Option (Grid 12) := box30312_4_gram34_leftRows.map Grid.ofRows
private theorem box30312_4_gram34_left_eq : splitChild? row30312Orientation.signs box30312_4_gram34_run0 0 0 1 6 (9123182465837) false = box30312_4_gram34_left := by decide +kernel

private def box30312_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram34_run0 0 0 1 6 (9123182465837) true).map Grid.toRows)
private def box30312_4_gram34_right : Option (Grid 12) := box30312_4_gram34_rightRows.map Grid.ofRows
private theorem box30312_4_gram34_right_eq : splitChild? row30312Orientation.signs box30312_4_gram34_run0 0 0 1 6 (9123182465837) true = box30312_4_gram34_right := by decide +kernel

private def box30312_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram34_left.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba6174513120321064a9b1a9a49893b73176217672a54295a975b372637276b174b15491ba61a7613270312072a59175a265b1657165706260526571a76150617651))).map Grid.toRows)
private def box30312_4_gram35_run0 : Option (Grid 12) := box30312_4_gram35_run0Rows.map Grid.ofRows
private theorem box30312_4_gram35_run0_eq : (box30312_4_gram34_left.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba6174513120321064a9b1a9a49893b73176217672a54295a975b372637276b174b15491ba61a7613270312072a59175a265b1657165706260526571a76150617651)) = box30312_4_gram35_run0 := by decide +kernel

private def box30312_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram35_run0.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba61))).map Grid.toRows)
private def box30312_4_gram35_run32 : Option (Grid 12) := box30312_4_gram35_run32Rows.map Grid.ofRows
private theorem box30312_4_gram35_run32_eq : (box30312_4_gram35_run0.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba61)) = box30312_4_gram35_run32 := by decide +kernel

private def box30312_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram35_run32.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265))).map Grid.toRows)
private def box30312_4_gram35_run64 : Option (Grid 12) := box30312_4_gram35_run64Rows.map Grid.ofRows
private theorem box30312_4_gram35_run64_eq : (box30312_4_gram35_run32.bind (run row30312Orientation.signs 32 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265)) = box30312_4_gram35_run64 := by decide +kernel

private def box30312_4_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram35_run64.bind (run row30312Orientation.signs 24 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175))).map Grid.toRows)
private def box30312_4_gram35_run96 : Option (Grid 12) := box30312_4_gram35_run96Rows.map Grid.ofRows
private theorem box30312_4_gram35_run96_eq : (box30312_4_gram35_run64.bind (run row30312Orientation.signs 24 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175)) = box30312_4_gram35_run96 := by decide +kernel

private theorem box30312_4_gram35_run : box30312_4_gram34_left.bind (run row30312Orientation.signs 120 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba6174513120321064a9b1a9a49893b73176217672a54295a975b372637276b174b15491ba61a7613270312072a59175a265b1657165706260526571a76150617651) = box30312_4_gram35_run96 :=
  run_from_eq row30312Orientation.signs 32 88 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba6174513120321064a9b1a9a49893b73176217672a54295a975b372637276b174b15491ba61a7613270312072a59175a265b1657165706260526571a76150617651 box30312_4_gram35_run0_eq (run_from_eq row30312Orientation.signs 32 56 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba61 box30312_4_gram35_run32_eq (run_from_eq row30312Orientation.signs 32 24 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265 box30312_4_gram35_run64_eq (box30312_4_gram35_run96_eq)))

def box30312_4_gram35 : Tree 12 := .close 120 0xba81b871ba61b86181bab8a9b1a9b8a6a9758694819498649672983287326471ba61a7618631b1a982a672a5a9759175a265b16571658194829382737492937263729342743276b165714271ba61a7618761975186313120321096ba81bab8a9b1a943a83176217672a5a9759175a265b165716598a481947492a39243929372637276b1a49165714271ba61a761975131203210b1a93176217672a59175a265b165716598a4637276b1a4916571ba6174513120321064a9b1a9a49893b73176217672a54295a975b372637276b174b15491ba61a7613270312072a59175a265b1657165706260526571a76150617651
private theorem box30312_4_gram35_checked : box30312_4_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram35_run (by decide +kernel)

private def box30312_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram34_right.bind (run row30312Orientation.signs 3 0x32706571a761))).map Grid.toRows)
private def box30312_4_gram36_run0 : Option (Grid 12) := box30312_4_gram36_run0Rows.map Grid.ofRows
private theorem box30312_4_gram36_run0_eq : (box30312_4_gram34_right.bind (run row30312Orientation.signs 3 0x32706571a761)) = box30312_4_gram36_run0 := by decide +kernel

private theorem box30312_4_gram36_run : box30312_4_gram34_right.bind (run row30312Orientation.signs 3 0x32706571a761) = box30312_4_gram36_run0 :=
  box30312_4_gram36_run0_eq

private def box30312_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram36_run0 0 0 5 6 (107567977117843) false).map Grid.toRows)
private def box30312_4_gram36_left : Option (Grid 12) := box30312_4_gram36_leftRows.map Grid.ofRows
private theorem box30312_4_gram36_left_eq : splitChild? row30312Orientation.signs box30312_4_gram36_run0 0 0 5 6 (107567977117843) false = box30312_4_gram36_left := by decide +kernel

private def box30312_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram36_run0 0 0 5 6 (107567977117843) true).map Grid.toRows)
private def box30312_4_gram36_right : Option (Grid 12) := box30312_4_gram36_rightRows.map Grid.ofRows
private theorem box30312_4_gram36_right_eq : splitChild? row30312Orientation.signs box30312_4_gram36_run0 0 0 5 6 (107567977117843) true = box30312_4_gram36_right := by decide +kernel

private def box30312_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram36_left.bind (run row30312Orientation.signs 32 0x61a881a6819491849832936186313120321096ba82a681a6937263723172863131203210637231723210317276b131203210b1a931766372321093b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152))).map Grid.toRows)
private def box30312_4_gram37_run0 : Option (Grid 12) := box30312_4_gram37_run0Rows.map Grid.ofRows
private theorem box30312_4_gram37_run0_eq : (box30312_4_gram36_left.bind (run row30312Orientation.signs 32 0x61a881a6819491849832936186313120321096ba82a681a6937263723172863131203210637231723210317276b131203210b1a931766372321093b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152)) = box30312_4_gram37_run0 := by decide +kernel

private def box30312_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram37_run0.bind (run row30312Orientation.signs 15 0x61a881a6819491849832936186313120321096ba82a681a6937263723172))).map Grid.toRows)
private def box30312_4_gram37_run32 : Option (Grid 12) := box30312_4_gram37_run32Rows.map Grid.ofRows
private theorem box30312_4_gram37_run32_eq : (box30312_4_gram37_run0.bind (run row30312Orientation.signs 15 0x61a881a6819491849832936186313120321096ba82a681a6937263723172)) = box30312_4_gram37_run32 := by decide +kernel

private theorem box30312_4_gram37_run : box30312_4_gram36_left.bind (run row30312Orientation.signs 47 0x61a881a6819491849832936186313120321096ba82a681a6937263723172863131203210637231723210317276b131203210b1a931766372321093b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152) = box30312_4_gram37_run32 :=
  run_from_eq row30312Orientation.signs 32 15 0x61a881a6819491849832936186313120321096ba82a681a6937263723172863131203210637231723210317276b131203210b1a931766372321093b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152 box30312_4_gram37_run0_eq (box30312_4_gram37_run32_eq)

def box30312_4_gram37 : Tree 12 := .close 47 0x61a881a6819491849832936186313120321096ba82a681a6937263723172863131203210637231723210317276b131203210b1a931766372321093b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152
private theorem box30312_4_gram37_checked : box30312_4_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram36_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram37_run (by decide +kernel)

private def box30312_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram36_right.bind (run row30312Orientation.signs 8 0x7651762121a672a56175a26571656152))).map Grid.toRows)
private def box30312_4_gram38_run0 : Option (Grid 12) := box30312_4_gram38_run0Rows.map Grid.ofRows
private theorem box30312_4_gram38_run0_eq : (box30312_4_gram36_right.bind (run row30312Orientation.signs 8 0x7651762121a672a56175a26571656152)) = box30312_4_gram38_run0 := by decide +kernel

private theorem box30312_4_gram38_run : box30312_4_gram36_right.bind (run row30312Orientation.signs 8 0x7651762121a672a56175a26571656152) = box30312_4_gram38_run0 :=
  box30312_4_gram38_run0_eq

def box30312_4_gram38 : Tree 12 := .close 8 0x7651762121a672a56175a26571656152
private theorem box30312_4_gram38_checked : box30312_4_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram38_run (by decide +kernel)

def box30312_4_gram36 : Tree 12 := .split 3 0x32706571a761 5 6 (107567977117843) box30312_4_gram37 box30312_4_gram38
private theorem box30312_4_gram36_checked : box30312_4_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram36_run box30312_4_gram36_left_eq box30312_4_gram36_right_eq box30312_4_gram37_checked box30312_4_gram38_checked

def box30312_4_gram34 : Tree 12 := .split 1 0xb195 1 6 (9123182465837) box30312_4_gram35 box30312_4_gram36
private theorem box30312_4_gram34_checked : box30312_4_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram34_run box30312_4_gram34_left_eq box30312_4_gram34_right_eq box30312_4_gram35_checked box30312_4_gram36_checked

private def box30312_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram33_right.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a57195a9752175749276b14271ba61425174b954b986a9b4a954a9b597b297b276a7b597b572a5b1a591a5a975967276b1ba61b597a7b597b5b1a5b59797b5b175))).map Grid.toRows)
private def box30312_4_gram39_run0 : Option (Grid 12) := box30312_4_gram39_run0Rows.map Grid.ofRows
private theorem box30312_4_gram39_run0_eq : (box30312_4_gram33_right.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a57195a9752175749276b14271ba61425174b954b986a9b4a954a9b597b297b276a7b597b572a5b1a591a5a975967276b1ba61b597a7b597b5b1a5b59797b5b175)) = box30312_4_gram39_run0 := by decide +kernel

private def box30312_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram39_run0.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a5))).map Grid.toRows)
private def box30312_4_gram39_run32 : Option (Grid 12) := box30312_4_gram39_run32Rows.map Grid.ofRows
private theorem box30312_4_gram39_run32_eq : (box30312_4_gram39_run0.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a5)) = box30312_4_gram39_run32 := by decide +kernel

private def box30312_4_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram39_run32.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297))).map Grid.toRows)
private def box30312_4_gram39_run64 : Option (Grid 12) := box30312_4_gram39_run64Rows.map Grid.ofRows
private theorem box30312_4_gram39_run64_eq : (box30312_4_gram39_run32.bind (run row30312Orientation.signs 32 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297)) = box30312_4_gram39_run64 := by decide +kernel

private def box30312_4_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram39_run64.bind (run row30312Orientation.signs 8 0xa39898a4a483a492a392439243829372))).map Grid.toRows)
private def box30312_4_gram39_run96 : Option (Grid 12) := box30312_4_gram39_run96Rows.map Grid.ofRows
private theorem box30312_4_gram39_run96_eq : (box30312_4_gram39_run64.bind (run row30312Orientation.signs 8 0xa39898a4a483a492a392439243829372)) = box30312_4_gram39_run96 := by decide +kernel

private theorem box30312_4_gram39_run : box30312_4_gram33_right.bind (run row30312Orientation.signs 104 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a57195a9752175749276b14271ba61425174b954b986a9b4a954a9b597b297b276a7b597b572a5b1a591a5a975967276b1ba61b597a7b597b5b1a5b59797b5b175) = box30312_4_gram39_run96 :=
  run_from_eq row30312Orientation.signs 32 72 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a57195a9752175749276b14271ba61425174b954b986a9b4a954a9b597b297b276a7b597b572a5b1a591a5a975967276b1ba61b597a7b597b5b1a5b59797b5b175 box30312_4_gram39_run0_eq (run_from_eq row30312Orientation.signs 32 40 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a5 box30312_4_gram39_run32_eq (run_from_eq row30312Orientation.signs 32 8 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297 box30312_4_gram39_run64_eq (box30312_4_gram39_run96_eq)))

def box30312_4_gram39 : Tree 12 := .close 104 0xa39898a4a483a492a3924392438293724271321042bab4a982a943a8a49892b782a6b276317697b5a2b572b5a975a27598a476b2a4927492a3926372615265b14271ba613120321093b792b7b597b297b2763176a7b597b5a2b572b521a5a2957195a975617565b27492b3726372b17276b14271ba613270312092b7b597b297b276a7b597b5a2b572b5a1b5b1a591a57195a9752175749276b14271ba61425174b954b986a9b4a954a9b597b297b276a7b597b572a5b1a591a5a975967276b1ba61b597a7b597b5b1a5b59797b5b175
private theorem box30312_4_gram39_checked : box30312_4_gram39.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram39_run (by decide +kernel)

def box30312_4_gram33 : Tree 12 := .split 1 0x6175 5 11 (-64837470614227) box30312_4_gram34 box30312_4_gram39
private theorem box30312_4_gram33_checked : box30312_4_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram33_run box30312_4_gram33_left_eq box30312_4_gram33_right_eq box30312_4_gram34_checked box30312_4_gram39_checked

def box30312_4_gram13 : Tree 12 := .split 0 0x0 5 6 (79504294932689) box30312_4_gram14 box30312_4_gram33
theorem box30312_4_gram13_checked : box30312_4_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram13_run box30312_4_gram13_left_eq box30312_4_gram13_right_eq box30312_4_gram14_checked box30312_4_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
