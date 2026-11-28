module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13233_15_start : Option (Grid 12) := box13233_15_startRows.map Grid.ofRows
private theorem box13233_15_start_eq : (some (angleStart row13233Pattern row13233Cuts (209329421742506, 209698857649439))) = box13233_15_start := by decide +kernel

private def box13233_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_start.bind (run row13233Orientation.signs 8 0x213032102130321021303210a9b69174))).map Grid.toRows)
private def box13233_15_gram0_run0 : Option (Grid 12) := box13233_15_gram0_run0Rows.map Grid.ofRows
private theorem box13233_15_gram0_run0_eq : (box13233_15_start.bind (run row13233Orientation.signs 8 0x213032102130321021303210a9b69174)) = box13233_15_gram0_run0 := by decide +kernel

private theorem box13233_15_gram0_run : box13233_15_start.bind (run row13233Orientation.signs 8 0x213032102130321021303210a9b69174) = box13233_15_gram0_run0 :=
  box13233_15_gram0_run0_eq

private def box13233_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram0_run0 0 0 4 8 (111479525621294) false).map Grid.toRows)
private def box13233_15_gram0_left : Option (Grid 12) := box13233_15_gram0_leftRows.map Grid.ofRows
private theorem box13233_15_gram0_left_eq : splitChild? row13233Orientation.signs box13233_15_gram0_run0 0 0 4 8 (111479525621294) false = box13233_15_gram0_left := by decide +kernel

private def box13233_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram0_run0 0 0 4 8 (111479525621294) true).map Grid.toRows)
private def box13233_15_gram0_right : Option (Grid 12) := box13233_15_gram0_rightRows.map Grid.ofRows
private theorem box13233_15_gram0_right_eq : splitChild? row13233Orientation.signs box13233_15_gram0_run0 0 0 4 8 (111479525621294) true = box13233_15_gram0_right := by decide +kernel

private theorem box13233_15_gram1_run : box13233_15_gram0_left.bind (run row13233Orientation.signs 0 0x0) = box13233_15_gram0_left :=
  run_from_zero row13233Orientation.signs 0 box13233_15_gram0_left

private def box13233_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram0_left 0 0 8 10 (-104906853276244) false).map Grid.toRows)
private def box13233_15_gram1_left : Option (Grid 12) := box13233_15_gram1_leftRows.map Grid.ofRows
private theorem box13233_15_gram1_left_eq : splitChild? row13233Orientation.signs box13233_15_gram0_left 0 0 8 10 (-104906853276244) false = box13233_15_gram1_left := by decide +kernel

private def box13233_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram0_left 0 0 8 10 (-104906853276244) true).map Grid.toRows)
private def box13233_15_gram1_right : Option (Grid 12) := box13233_15_gram1_rightRows.map Grid.ofRows
private theorem box13233_15_gram1_right_eq : splitChild? row13233Orientation.signs box13233_15_gram0_left 0 0 8 10 (-104906853276244) true = box13233_15_gram1_right := by decide +kernel

private def box13233_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_15_gram2_run0 : Option (Grid 12) := box13233_15_gram2_run0Rows.map Grid.ofRows
private theorem box13233_15_gram2_run0_eq : (box13233_15_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_15_gram2_run0 := by decide +kernel

private theorem box13233_15_gram2_run : box13233_15_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_15_gram2_run0 :=
  box13233_15_gram2_run0_eq

def box13233_15_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_15_gram2_checked : box13233_15_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram2_run (by decide +kernel)

private theorem box13233_15_gram3_run : box13233_15_gram1_right.bind (run row13233Orientation.signs 0 0x0) = box13233_15_gram1_right :=
  run_from_zero row13233Orientation.signs 0 box13233_15_gram1_right

private def box13233_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram1_right 0 0 4 8 (70677948787448) false).map Grid.toRows)
private def box13233_15_gram3_left : Option (Grid 12) := box13233_15_gram3_leftRows.map Grid.ofRows
private theorem box13233_15_gram3_left_eq : splitChild? row13233Orientation.signs box13233_15_gram1_right 0 0 4 8 (70677948787448) false = box13233_15_gram3_left := by decide +kernel

private def box13233_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram1_right 0 0 4 8 (70677948787448) true).map Grid.toRows)
private def box13233_15_gram3_right : Option (Grid 12) := box13233_15_gram3_rightRows.map Grid.ofRows
private theorem box13233_15_gram3_right_eq : splitChild? row13233Orientation.signs box13233_15_gram1_right 0 0 4 8 (70677948787448) true = box13233_15_gram3_right := by decide +kernel

private def box13233_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram3_left.bind (run row13233Orientation.signs 25 0x8374431040314310438774838473403143104387748340314310438774834031431043877483403143104031431040314387))).map Grid.toRows)
private def box13233_15_gram4_run0 : Option (Grid 12) := box13233_15_gram4_run0Rows.map Grid.ofRows
private theorem box13233_15_gram4_run0_eq : (box13233_15_gram3_left.bind (run row13233Orientation.signs 25 0x8374431040314310438774838473403143104387748340314310438774834031431043877483403143104031431040314387)) = box13233_15_gram4_run0 := by decide +kernel

private theorem box13233_15_gram4_run : box13233_15_gram3_left.bind (run row13233Orientation.signs 25 0x8374431040314310438774838473403143104387748340314310438774834031431043877483403143104031431040314387) = box13233_15_gram4_run0 :=
  box13233_15_gram4_run0_eq

def box13233_15_gram4 : Tree 12 := .close 25 0x8374431040314310438774838473403143104387748340314310438774834031431043877483403143104031431040314387
private theorem box13233_15_gram4_checked : box13233_15_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram4_run (by decide +kernel)

private def box13233_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram3_right.bind (run row13233Orientation.signs 1 0x4387))).map Grid.toRows)
private def box13233_15_gram5_run0 : Option (Grid 12) := box13233_15_gram5_run0Rows.map Grid.ofRows
private theorem box13233_15_gram5_run0_eq : (box13233_15_gram3_right.bind (run row13233Orientation.signs 1 0x4387)) = box13233_15_gram5_run0 := by decide +kernel

private theorem box13233_15_gram5_run : box13233_15_gram3_right.bind (run row13233Orientation.signs 1 0x4387) = box13233_15_gram5_run0 :=
  box13233_15_gram5_run0_eq

private def box13233_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram5_run0 0 0 8 10 (-67391612614923) false).map Grid.toRows)
private def box13233_15_gram5_left : Option (Grid 12) := box13233_15_gram5_leftRows.map Grid.ofRows
private theorem box13233_15_gram5_left_eq : splitChild? row13233Orientation.signs box13233_15_gram5_run0 0 0 8 10 (-67391612614923) false = box13233_15_gram5_left := by decide +kernel

private def box13233_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram5_run0 0 0 8 10 (-67391612614923) true).map Grid.toRows)
private def box13233_15_gram5_right : Option (Grid 12) := box13233_15_gram5_rightRows.map Grid.ofRows
private theorem box13233_15_gram5_right_eq : splitChild? row13233Orientation.signs box13233_15_gram5_run0 0 0 8 10 (-67391612614923) true = box13233_15_gram5_right := by decide +kernel

private def box13233_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram5_left.bind (run row13233Orientation.signs 5 0x4310403143104031a387))).map Grid.toRows)
private def box13233_15_gram6_run0 : Option (Grid 12) := box13233_15_gram6_run0Rows.map Grid.ofRows
private theorem box13233_15_gram6_run0_eq : (box13233_15_gram5_left.bind (run row13233Orientation.signs 5 0x4310403143104031a387)) = box13233_15_gram6_run0 := by decide +kernel

private theorem box13233_15_gram6_run : box13233_15_gram5_left.bind (run row13233Orientation.signs 5 0x4310403143104031a387) = box13233_15_gram6_run0 :=
  box13233_15_gram6_run0_eq

private def box13233_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram6_run0 0 0 4 8 (91078737204371) false).map Grid.toRows)
private def box13233_15_gram6_left : Option (Grid 12) := box13233_15_gram6_leftRows.map Grid.ofRows
private theorem box13233_15_gram6_left_eq : splitChild? row13233Orientation.signs box13233_15_gram6_run0 0 0 4 8 (91078737204371) false = box13233_15_gram6_left := by decide +kernel

private def box13233_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram6_run0 0 0 4 8 (91078737204371) true).map Grid.toRows)
private def box13233_15_gram6_right : Option (Grid 12) := box13233_15_gram6_rightRows.map Grid.ofRows
private theorem box13233_15_gram6_right_eq : splitChild? row13233Orientation.signs box13233_15_gram6_run0 0 0 4 8 (91078737204371) true = box13233_15_gram6_right := by decide +kernel

private def box13233_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram6_left.bind (run row13233Orientation.signs 8 0x108380414031431081a3814340314387))).map Grid.toRows)
private def box13233_15_gram7_run0 : Option (Grid 12) := box13233_15_gram7_run0Rows.map Grid.ofRows
private theorem box13233_15_gram7_run0_eq : (box13233_15_gram6_left.bind (run row13233Orientation.signs 8 0x108380414031431081a3814340314387)) = box13233_15_gram7_run0 := by decide +kernel

private theorem box13233_15_gram7_run : box13233_15_gram6_left.bind (run row13233Orientation.signs 8 0x108380414031431081a3814340314387) = box13233_15_gram7_run0 :=
  box13233_15_gram7_run0_eq

def box13233_15_gram7 : Tree 12 := .close 8 0x108380414031431081a3814340314387
private theorem box13233_15_gram7_checked : box13233_15_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram7_run (by decide +kernel)

private def box13233_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram6_right.bind (run row13233Orientation.signs 32 0x312032a621a3a26332a0a23063b99384a084b341a0314310b3a863a863984398b3a7b19786949384a25393a1a0414031b7a864a893a84387b8a491a4a984a584))).map Grid.toRows)
private def box13233_15_gram8_run0 : Option (Grid 12) := box13233_15_gram8_run0Rows.map Grid.ofRows
private theorem box13233_15_gram8_run0_eq : (box13233_15_gram6_right.bind (run row13233Orientation.signs 32 0x312032a621a3a26332a0a23063b99384a084b341a0314310b3a863a863984398b3a7b19786949384a25393a1a0414031b7a864a893a84387b8a491a4a984a584)) = box13233_15_gram8_run0 := by decide +kernel

private theorem box13233_15_gram8_run : box13233_15_gram6_right.bind (run row13233Orientation.signs 32 0x312032a621a3a26332a0a23063b99384a084b341a0314310b3a863a863984398b3a7b19786949384a25393a1a0414031b7a864a893a84387b8a491a4a984a584) = box13233_15_gram8_run0 :=
  box13233_15_gram8_run0_eq

def box13233_15_gram8 : Tree 12 := .close 32 0x312032a621a3a26332a0a23063b99384a084b341a0314310b3a863a863984398b3a7b19786949384a25393a1a0414031b7a864a893a84387b8a491a4a984a584
private theorem box13233_15_gram8_checked : box13233_15_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram8_run (by decide +kernel)

def box13233_15_gram6 : Tree 12 := .split 5 0x4310403143104031a387 4 8 (91078737204371) box13233_15_gram7 box13233_15_gram8
private theorem box13233_15_gram6_checked : box13233_15_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box13233_15_gram6_run box13233_15_gram6_left_eq box13233_15_gram6_right_eq box13233_15_gram7_checked box13233_15_gram8_checked

private theorem box13233_15_gram9_run : box13233_15_gram5_right.bind (run row13233Orientation.signs 0 0x0) = box13233_15_gram5_right :=
  run_from_zero row13233Orientation.signs 0 box13233_15_gram5_right

private def box13233_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram5_right 0 0 4 8 (91078737204371) false).map Grid.toRows)
private def box13233_15_gram9_left : Option (Grid 12) := box13233_15_gram9_leftRows.map Grid.ofRows
private theorem box13233_15_gram9_left_eq : splitChild? row13233Orientation.signs box13233_15_gram5_right 0 0 4 8 (91078737204371) false = box13233_15_gram9_left := by decide +kernel

private def box13233_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram5_right 0 0 4 8 (91078737204371) true).map Grid.toRows)
private def box13233_15_gram9_right : Option (Grid 12) := box13233_15_gram9_rightRows.map Grid.ofRows
private theorem box13233_15_gram9_right_eq : splitChild? row13233Orientation.signs box13233_15_gram5_right 0 0 4 8 (91078737204371) true = box13233_15_gram9_right := by decide +kernel

private def box13233_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram9_left.bind (run row13233Orientation.signs 32 0x40314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310b094908440314310a041904140314387))).map Grid.toRows)
private def box13233_15_gram10_run0 : Option (Grid 12) := box13233_15_gram10_run0Rows.map Grid.ofRows
private theorem box13233_15_gram10_run0_eq : (box13233_15_gram9_left.bind (run row13233Orientation.signs 32 0x40314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310b094908440314310a041904140314387)) = box13233_15_gram10_run0 := by decide +kernel

private def box13233_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram10_run0.bind (run row13233Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box13233_15_gram10_run32 : Option (Grid 12) := box13233_15_gram10_run32Rows.map Grid.ofRows
private theorem box13233_15_gram10_run32_eq : (box13233_15_gram10_run0.bind (run row13233Orientation.signs 2 0x40314310)) = box13233_15_gram10_run32 := by decide +kernel

private theorem box13233_15_gram10_run : box13233_15_gram9_left.bind (run row13233Orientation.signs 34 0x40314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310b094908440314310a041904140314387) = box13233_15_gram10_run32 :=
  run_from_eq row13233Orientation.signs 32 2 0x40314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310b094908440314310a041904140314387 box13233_15_gram10_run0_eq (box13233_15_gram10_run32_eq)

private def box13233_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram10_run32 0 0 8 10 (-48633992284263) false).map Grid.toRows)
private def box13233_15_gram10_left : Option (Grid 12) := box13233_15_gram10_leftRows.map Grid.ofRows
private theorem box13233_15_gram10_left_eq : splitChild? row13233Orientation.signs box13233_15_gram10_run32 0 0 8 10 (-48633992284263) false = box13233_15_gram10_left := by decide +kernel

private def box13233_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram10_run32 0 0 8 10 (-48633992284263) true).map Grid.toRows)
private def box13233_15_gram10_right : Option (Grid 12) := box13233_15_gram10_rightRows.map Grid.ofRows
private theorem box13233_15_gram10_right_eq : splitChild? row13233Orientation.signs box13233_15_gram10_run32 0 0 8 10 (-48633992284263) true = box13233_15_gram10_right := by decide +kernel

private def box13233_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram10_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_15_gram11_run0 : Option (Grid 12) := box13233_15_gram11_run0Rows.map Grid.ofRows
private theorem box13233_15_gram11_run0_eq : (box13233_15_gram10_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_15_gram11_run0 := by decide +kernel

private theorem box13233_15_gram11_run : box13233_15_gram10_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_15_gram11_run0 :=
  box13233_15_gram11_run0_eq

def box13233_15_gram11 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_15_gram11_checked : box13233_15_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram11_run (by decide +kernel)

private def box13233_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram10_right.bind (run row13233Orientation.signs 32 0x60b940314310438790a6a384a08474834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431060b9b0a84387748340314310a296b9a4a9844031a940a3874387b8a4a08490847483708380434310))).map Grid.toRows)
private def box13233_15_gram12_run0 : Option (Grid 12) := box13233_15_gram12_run0Rows.map Grid.ofRows
private theorem box13233_15_gram12_run0_eq : (box13233_15_gram10_right.bind (run row13233Orientation.signs 32 0x60b940314310438790a6a384a08474834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431060b9b0a84387748340314310a296b9a4a9844031a940a3874387b8a4a08490847483708380434310)) = box13233_15_gram12_run0 := by decide +kernel

private def box13233_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram12_run0.bind (run row13233Orientation.signs 22 0x60b940314310438790a6a384a084748340314310438774834031431043877483403143104387748340314310))).map Grid.toRows)
private def box13233_15_gram12_run32 : Option (Grid 12) := box13233_15_gram12_run32Rows.map Grid.ofRows
private theorem box13233_15_gram12_run32_eq : (box13233_15_gram12_run0.bind (run row13233Orientation.signs 22 0x60b940314310438790a6a384a084748340314310438774834031431043877483403143104387748340314310)) = box13233_15_gram12_run32 := by decide +kernel

private theorem box13233_15_gram12_run : box13233_15_gram10_right.bind (run row13233Orientation.signs 54 0x60b940314310438790a6a384a08474834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431060b9b0a84387748340314310a296b9a4a9844031a940a3874387b8a4a08490847483708380434310) = box13233_15_gram12_run32 :=
  run_from_eq row13233Orientation.signs 32 22 0x60b940314310438790a6a384a08474834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431060b9b0a84387748340314310a296b9a4a9844031a940a3874387b8a4a08490847483708380434310 box13233_15_gram12_run0_eq (box13233_15_gram12_run32_eq)

private def box13233_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram12_run32 0 0 4 8 (80878342995909) false).map Grid.toRows)
private def box13233_15_gram12_left : Option (Grid 12) := box13233_15_gram12_leftRows.map Grid.ofRows
private theorem box13233_15_gram12_left_eq : splitChild? row13233Orientation.signs box13233_15_gram12_run32 0 0 4 8 (80878342995909) false = box13233_15_gram12_left := by decide +kernel

private def box13233_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram12_run32 0 0 4 8 (80878342995909) true).map Grid.toRows)
private def box13233_15_gram12_right : Option (Grid 12) := box13233_15_gram12_rightRows.map Grid.ofRows
private theorem box13233_15_gram12_right_eq : splitChild? row13233Orientation.signs box13233_15_gram12_run32 0 0 4 8 (80878342995909) true = box13233_15_gram12_right := by decide +kernel

private def box13233_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram12_left.bind (run row13233Orientation.signs 32 0x321032b921a992a6a296b2859384a18491848143927182a072a0a260a2307230213060b9b3a8b0a8b387438790a6b9a4b8a4a98497849184a084908470847483814380437043403132a04310))).map Grid.toRows)
private def box13233_15_gram13_run0 : Option (Grid 12) := box13233_15_gram13_run0Rows.map Grid.ofRows
private theorem box13233_15_gram13_run0_eq : (box13233_15_gram12_left.bind (run row13233Orientation.signs 32 0x321032b921a992a6a296b2859384a18491848143927182a072a0a260a2307230213060b9b3a8b0a8b387438790a6b9a4b8a4a98497849184a084908470847483814380437043403132a04310)) = box13233_15_gram13_run0 := by decide +kernel

private def box13233_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram13_run0.bind (run row13233Orientation.signs 6 0x321032b921a992a6a296b285))).map Grid.toRows)
private def box13233_15_gram13_run32 : Option (Grid 12) := box13233_15_gram13_run32Rows.map Grid.ofRows
private theorem box13233_15_gram13_run32_eq : (box13233_15_gram13_run0.bind (run row13233Orientation.signs 6 0x321032b921a992a6a296b285)) = box13233_15_gram13_run32 := by decide +kernel

private theorem box13233_15_gram13_run : box13233_15_gram12_left.bind (run row13233Orientation.signs 38 0x321032b921a992a6a296b2859384a18491848143927182a072a0a260a2307230213060b9b3a8b0a8b387438790a6b9a4b8a4a98497849184a084908470847483814380437043403132a04310) = box13233_15_gram13_run32 :=
  run_from_eq row13233Orientation.signs 32 6 0x321032b921a992a6a296b2859384a18491848143927182a072a0a260a2307230213060b9b3a8b0a8b387438790a6b9a4b8a4a98497849184a084908470847483814380437043403132a04310 box13233_15_gram13_run0_eq (box13233_15_gram13_run32_eq)

def box13233_15_gram13 : Tree 12 := .close 38 0x321032b921a992a6a296b2859384a18491848143927182a072a0a260a2307230213060b9b3a8b0a8b387438790a6b9a4b8a4a98497849184a084908470847483814380437043403132a04310
private theorem box13233_15_gram13_checked : box13233_15_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram13_run (by decide +kernel)

private def box13233_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram12_right.bind (run row13233Orientation.signs 32 0x312021a932a892a6a29682b5a384927172a0b290a260a2307230213060b9b0a892a690a6b9a4b8a4a9849184a08490847084814380437043403132a0a2304310))).map Grid.toRows)
private def box13233_15_gram14_run0 : Option (Grid 12) := box13233_15_gram14_run0Rows.map Grid.ofRows
private theorem box13233_15_gram14_run0_eq : (box13233_15_gram12_right.bind (run row13233Orientation.signs 32 0x312021a932a892a6a29682b5a384927172a0b290a260a2307230213060b9b0a892a690a6b9a4b8a4a9849184a08490847084814380437043403132a0a2304310)) = box13233_15_gram14_run0 := by decide +kernel

private theorem box13233_15_gram14_run : box13233_15_gram12_right.bind (run row13233Orientation.signs 32 0x312021a932a892a6a29682b5a384927172a0b290a260a2307230213060b9b0a892a690a6b9a4b8a4a9849184a08490847084814380437043403132a0a2304310) = box13233_15_gram14_run0 :=
  box13233_15_gram14_run0_eq

def box13233_15_gram14 : Tree 12 := .close 32 0x312021a932a892a6a29682b5a384927172a0b290a260a2307230213060b9b0a892a690a6b9a4b8a4a9849184a08490847084814380437043403132a0a2304310
private theorem box13233_15_gram14_checked : box13233_15_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram14_run (by decide +kernel)

def box13233_15_gram12 : Tree 12 := .split 54 0x60b940314310438790a6a384a08474834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310438774834031431060b9b0a84387748340314310a296b9a4a9844031a940a3874387b8a4a08490847483708380434310 4 8 (80878342995909) box13233_15_gram13 box13233_15_gram14
private theorem box13233_15_gram12_checked : box13233_15_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram12_run box13233_15_gram12_left_eq box13233_15_gram12_right_eq box13233_15_gram13_checked box13233_15_gram14_checked

def box13233_15_gram10 : Tree 12 := .split 34 0x40314310438774834031431043877483403143104387748340314310438774834031431043877483403143104387748340314310b094908440314310a041904140314387 8 10 (-48633992284263) box13233_15_gram11 box13233_15_gram12
private theorem box13233_15_gram10_checked : box13233_15_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box13233_15_gram10_run box13233_15_gram10_left_eq box13233_15_gram10_right_eq box13233_15_gram11_checked box13233_15_gram12_checked

private def box13233_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram9_right.bind (run row13233Orientation.signs 2 0x64a84387))).map Grid.toRows)
private def box13233_15_gram15_run0 : Option (Grid 12) := box13233_15_gram15_run0Rows.map Grid.ofRows
private theorem box13233_15_gram15_run0_eq : (box13233_15_gram9_right.bind (run row13233Orientation.signs 2 0x64a84387)) = box13233_15_gram15_run0 := by decide +kernel

private theorem box13233_15_gram15_run : box13233_15_gram9_right.bind (run row13233Orientation.signs 2 0x64a84387) = box13233_15_gram15_run0 :=
  box13233_15_gram15_run0_eq

private def box13233_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram15_run0 0 0 8 10 (-48633992284263) false).map Grid.toRows)
private def box13233_15_gram15_left : Option (Grid 12) := box13233_15_gram15_leftRows.map Grid.ofRows
private theorem box13233_15_gram15_left_eq : splitChild? row13233Orientation.signs box13233_15_gram15_run0 0 0 8 10 (-48633992284263) false = box13233_15_gram15_left := by decide +kernel

private def box13233_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram15_run0 0 0 8 10 (-48633992284263) true).map Grid.toRows)
private def box13233_15_gram15_right : Option (Grid 12) := box13233_15_gram15_rightRows.map Grid.ofRows
private theorem box13233_15_gram15_right_eq : splitChild? row13233Orientation.signs box13233_15_gram15_run0 0 0 8 10 (-48633992284263) true = box13233_15_gram15_right := by decide +kernel

private def box13233_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram15_left.bind (run row13233Orientation.signs 5 0x804181a3403143a8a387))).map Grid.toRows)
private def box13233_15_gram16_run0 : Option (Grid 12) := box13233_15_gram16_run0Rows.map Grid.ofRows
private theorem box13233_15_gram16_run0_eq : (box13233_15_gram15_left.bind (run row13233Orientation.signs 5 0x804181a3403143a8a387)) = box13233_15_gram16_run0 := by decide +kernel

private theorem box13233_15_gram16_run : box13233_15_gram15_left.bind (run row13233Orientation.signs 5 0x804181a3403143a8a387) = box13233_15_gram16_run0 :=
  box13233_15_gram16_run0_eq

def box13233_15_gram16 : Tree 12 := .close 5 0x804181a3403143a8a387
private theorem box13233_15_gram16_checked : box13233_15_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram16_run (by decide +kernel)

private def box13233_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram15_right.bind (run row13233Orientation.signs 3 0xa387a0414031))).map Grid.toRows)
private def box13233_15_gram17_run0 : Option (Grid 12) := box13233_15_gram17_run0Rows.map Grid.ofRows
private theorem box13233_15_gram17_run0_eq : (box13233_15_gram15_right.bind (run row13233Orientation.signs 3 0xa387a0414031)) = box13233_15_gram17_run0 := by decide +kernel

private theorem box13233_15_gram17_run : box13233_15_gram15_right.bind (run row13233Orientation.signs 3 0xa387a0414031) = box13233_15_gram17_run0 :=
  box13233_15_gram17_run0_eq

private def box13233_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram17_run0 0 0 4 8 (101279131412832) false).map Grid.toRows)
private def box13233_15_gram17_left : Option (Grid 12) := box13233_15_gram17_leftRows.map Grid.ofRows
private theorem box13233_15_gram17_left_eq : splitChild? row13233Orientation.signs box13233_15_gram17_run0 0 0 4 8 (101279131412832) false = box13233_15_gram17_left := by decide +kernel

private def box13233_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram17_run0 0 0 4 8 (101279131412832) true).map Grid.toRows)
private def box13233_15_gram17_right : Option (Grid 12) := box13233_15_gram17_rightRows.map Grid.ofRows
private theorem box13233_15_gram17_right_eq : splitChild? row13233Orientation.signs box13233_15_gram17_run0 0 0 4 8 (101279131412832) true = box13233_15_gram17_right := by decide +kernel

private def box13233_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram17_left.bind (run row13233Orientation.signs 4 0x4031431043878694))).map Grid.toRows)
private def box13233_15_gram18_run0 : Option (Grid 12) := box13233_15_gram18_run0Rows.map Grid.ofRows
private theorem box13233_15_gram18_run0_eq : (box13233_15_gram17_left.bind (run row13233Orientation.signs 4 0x4031431043878694)) = box13233_15_gram18_run0 := by decide +kernel

private theorem box13233_15_gram18_run : box13233_15_gram17_left.bind (run row13233Orientation.signs 4 0x4031431043878694) = box13233_15_gram18_run0 :=
  box13233_15_gram18_run0_eq

private def box13233_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram18_run0 0 0 8 10 (-39255182118933) false).map Grid.toRows)
private def box13233_15_gram18_left : Option (Grid 12) := box13233_15_gram18_leftRows.map Grid.ofRows
private theorem box13233_15_gram18_left_eq : splitChild? row13233Orientation.signs box13233_15_gram18_run0 0 0 8 10 (-39255182118933) false = box13233_15_gram18_left := by decide +kernel

private def box13233_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram18_run0 0 0 8 10 (-39255182118933) true).map Grid.toRows)
private def box13233_15_gram18_right : Option (Grid 12) := box13233_15_gram18_rightRows.map Grid.ofRows
private theorem box13233_15_gram18_right_eq : splitChild? row13233Orientation.signs box13233_15_gram18_run0 0 0 8 10 (-39255182118933) true = box13233_15_gram18_right := by decide +kernel

private def box13233_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram18_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_15_gram19_run0 : Option (Grid 12) := box13233_15_gram19_run0Rows.map Grid.ofRows
private theorem box13233_15_gram19_run0_eq : (box13233_15_gram18_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_15_gram19_run0 := by decide +kernel

private theorem box13233_15_gram19_run : box13233_15_gram18_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_15_gram19_run0 :=
  box13233_15_gram19_run0_eq

def box13233_15_gram19 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_15_gram19_checked : box13233_15_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram19_run (by decide +kernel)

private def box13233_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram18_right.bind (run row13233Orientation.signs 24 0x4310409890a6a086a094809480434031431090a6a084608480434031431086b964a943a8a387b9a4b8a4a98440314310))).map Grid.toRows)
private def box13233_15_gram20_run0 : Option (Grid 12) := box13233_15_gram20_run0Rows.map Grid.ofRows
private theorem box13233_15_gram20_run0_eq : (box13233_15_gram18_right.bind (run row13233Orientation.signs 24 0x4310409890a6a086a094809480434031431090a6a084608480434031431086b964a943a8a387b9a4b8a4a98440314310)) = box13233_15_gram20_run0 := by decide +kernel

private theorem box13233_15_gram20_run : box13233_15_gram18_right.bind (run row13233Orientation.signs 24 0x4310409890a6a086a094809480434031431090a6a084608480434031431086b964a943a8a387b9a4b8a4a98440314310) = box13233_15_gram20_run0 :=
  box13233_15_gram20_run0_eq

def box13233_15_gram20 : Tree 12 := .close 24 0x4310409890a6a086a094809480434031431090a6a084608480434031431086b964a943a8a387b9a4b8a4a98440314310
private theorem box13233_15_gram20_checked : box13233_15_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram20_run (by decide +kernel)

def box13233_15_gram18 : Tree 12 := .split 4 0x4031431043878694 8 10 (-39255182118933) box13233_15_gram19 box13233_15_gram20
private theorem box13233_15_gram18_checked : box13233_15_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box13233_15_gram18_run box13233_15_gram18_left_eq box13233_15_gram18_right_eq box13233_15_gram19_checked box13233_15_gram20_checked

private def box13233_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram17_right.bind (run row13233Orientation.signs 17 0xa08440314310403143104031431064a8a2969286403186b943a8b9a4b8a48694a984))).map Grid.toRows)
private def box13233_15_gram21_run0 : Option (Grid 12) := box13233_15_gram21_run0Rows.map Grid.ofRows
private theorem box13233_15_gram21_run0_eq : (box13233_15_gram17_right.bind (run row13233Orientation.signs 17 0xa08440314310403143104031431064a8a2969286403186b943a8b9a4b8a48694a984)) = box13233_15_gram21_run0 := by decide +kernel

private theorem box13233_15_gram21_run : box13233_15_gram17_right.bind (run row13233Orientation.signs 17 0xa08440314310403143104031431064a8a2969286403186b943a8b9a4b8a48694a984) = box13233_15_gram21_run0 :=
  box13233_15_gram21_run0_eq

private def box13233_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram21_run0 0 0 8 10 (-39255182118933) false).map Grid.toRows)
private def box13233_15_gram21_left : Option (Grid 12) := box13233_15_gram21_leftRows.map Grid.ofRows
private theorem box13233_15_gram21_left_eq : splitChild? row13233Orientation.signs box13233_15_gram21_run0 0 0 8 10 (-39255182118933) false = box13233_15_gram21_left := by decide +kernel

private def box13233_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram21_run0 0 0 8 10 (-39255182118933) true).map Grid.toRows)
private def box13233_15_gram21_right : Option (Grid 12) := box13233_15_gram21_rightRows.map Grid.ofRows
private theorem box13233_15_gram21_right_eq : splitChild? row13233Orientation.signs box13233_15_gram21_run0 0 0 8 10 (-39255182118933) true = box13233_15_gram21_right := by decide +kernel

private def box13233_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram21_left.bind (run row13233Orientation.signs 3 0x304143a8a387))).map Grid.toRows)
private def box13233_15_gram22_run0 : Option (Grid 12) := box13233_15_gram22_run0Rows.map Grid.ofRows
private theorem box13233_15_gram22_run0_eq : (box13233_15_gram21_left.bind (run row13233Orientation.signs 3 0x304143a8a387)) = box13233_15_gram22_run0 := by decide +kernel

private theorem box13233_15_gram22_run : box13233_15_gram21_left.bind (run row13233Orientation.signs 3 0x304143a8a387) = box13233_15_gram22_run0 :=
  box13233_15_gram22_run0_eq

def box13233_15_gram22 : Tree 12 := .close 3 0x304143a8a387
private theorem box13233_15_gram22_checked : box13233_15_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram22_run (by decide +kernel)

private def box13233_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram21_right.bind (run row13233Orientation.signs 32 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086a094918490846084917481a381438043403182a02130431086b964a9b6a874a843a842a8a38792a690a6a296a086b9a4b8a4a984a08460848043403132a04310))).map Grid.toRows)
private def box13233_15_gram23_run0 : Option (Grid 12) := box13233_15_gram23_run0Rows.map Grid.ofRows
private theorem box13233_15_gram23_run0_eq : (box13233_15_gram21_right.bind (run row13233Orientation.signs 32 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086a094918490846084917481a381438043403182a02130431086b964a9b6a874a843a842a8a38792a690a6a296a086b9a4b8a4a984a08460848043403132a04310)) = box13233_15_gram23_run0 := by decide +kernel

private def box13233_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram23_run0.bind (run row13233Orientation.signs 15 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086))).map Grid.toRows)
private def box13233_15_gram23_run32 : Option (Grid 12) := box13233_15_gram23_run32Rows.map Grid.ofRows
private theorem box13233_15_gram23_run32_eq : (box13233_15_gram23_run0.bind (run row13233Orientation.signs 15 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086)) = box13233_15_gram23_run32 := by decide +kernel

private theorem box13233_15_gram23_run : box13233_15_gram21_right.bind (run row13233Orientation.signs 47 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086a094918490846084917481a381438043403182a02130431086b964a9b6a874a843a842a8a38792a690a6a296a086b9a4b8a4a984a08460848043403132a04310) = box13233_15_gram23_run32 :=
  run_from_eq row13233Orientation.signs 32 15 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086a094918490846084917481a381438043403182a02130431086b964a9b6a874a843a842a8a38792a690a6a296a086b9a4b8a4a984a08460848043403132a04310 box13233_15_gram23_run0_eq (box13233_15_gram23_run32_eq)

def box13233_15_gram23 : Tree 12 := .close 47 0xb296b28592a482a3423132a02130321021a9b6a8a2964296a0969286a086a094918490846084917481a381438043403182a02130431086b964a9b6a874a843a842a8a38792a690a6a296a086b9a4b8a4a984a08460848043403132a04310
private theorem box13233_15_gram23_checked : box13233_15_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram23_run (by decide +kernel)

def box13233_15_gram21 : Tree 12 := .split 17 0xa08440314310403143104031431064a8a2969286403186b943a8b9a4b8a48694a984 8 10 (-39255182118933) box13233_15_gram22 box13233_15_gram23
private theorem box13233_15_gram21_checked : box13233_15_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram21_run box13233_15_gram21_left_eq box13233_15_gram21_right_eq box13233_15_gram22_checked box13233_15_gram23_checked

def box13233_15_gram17 : Tree 12 := .split 3 0xa387a0414031 4 8 (101279131412832) box13233_15_gram18 box13233_15_gram21
private theorem box13233_15_gram17_checked : box13233_15_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram17_run box13233_15_gram17_left_eq box13233_15_gram17_right_eq box13233_15_gram18_checked box13233_15_gram21_checked

def box13233_15_gram15 : Tree 12 := .split 2 0x64a84387 8 10 (-48633992284263) box13233_15_gram16 box13233_15_gram17
private theorem box13233_15_gram15_checked : box13233_15_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram15_run box13233_15_gram15_left_eq box13233_15_gram15_right_eq box13233_15_gram16_checked box13233_15_gram17_checked

def box13233_15_gram9 : Tree 12 := .split 0 0x0 4 8 (91078737204371) box13233_15_gram10 box13233_15_gram15
private theorem box13233_15_gram9_checked : box13233_15_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram9_run box13233_15_gram9_left_eq box13233_15_gram9_right_eq box13233_15_gram10_checked box13233_15_gram15_checked

def box13233_15_gram5 : Tree 12 := .split 1 0x4387 8 10 (-67391612614923) box13233_15_gram6 box13233_15_gram9
private theorem box13233_15_gram5_checked : box13233_15_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram5_run box13233_15_gram5_left_eq box13233_15_gram5_right_eq box13233_15_gram6_checked box13233_15_gram9_checked

def box13233_15_gram3 : Tree 12 := .split 0 0x0 4 8 (70677948787448) box13233_15_gram4 box13233_15_gram5
private theorem box13233_15_gram3_checked : box13233_15_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram3_run box13233_15_gram3_left_eq box13233_15_gram3_right_eq box13233_15_gram4_checked box13233_15_gram5_checked

def box13233_15_gram1 : Tree 12 := .split 0 0x0 8 10 (-104906853276244) box13233_15_gram2 box13233_15_gram3
private theorem box13233_15_gram1_checked : box13233_15_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_15_gram1_run box13233_15_gram1_left_eq box13233_15_gram1_right_eq box13233_15_gram2_checked box13233_15_gram3_checked

private def box13233_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram0_right.bind (run row13233Orientation.signs 1 0x5487))).map Grid.toRows)
private def box13233_15_gram24_run0 : Option (Grid 12) := box13233_15_gram24_run0Rows.map Grid.ofRows
private theorem box13233_15_gram24_run0_eq : (box13233_15_gram0_right.bind (run row13233Orientation.signs 1 0x5487)) = box13233_15_gram24_run0 := by decide +kernel

private theorem box13233_15_gram24_run : box13233_15_gram0_right.bind (run row13233Orientation.signs 1 0x5487) = box13233_15_gram24_run0 :=
  box13233_15_gram24_run0_eq

private def box13233_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram24_run0 0 0 8 10 (-86384240094495) false).map Grid.toRows)
private def box13233_15_gram24_left : Option (Grid 12) := box13233_15_gram24_leftRows.map Grid.ofRows
private theorem box13233_15_gram24_left_eq : splitChild? row13233Orientation.signs box13233_15_gram24_run0 0 0 8 10 (-86384240094495) false = box13233_15_gram24_left := by decide +kernel

private def box13233_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram24_run0 0 0 8 10 (-86384240094495) true).map Grid.toRows)
private def box13233_15_gram24_right : Option (Grid 12) := box13233_15_gram24_rightRows.map Grid.ofRows
private theorem box13233_15_gram24_right_eq : splitChild? row13233Orientation.signs box13233_15_gram24_run0 0 0 8 10 (-86384240094495) true = box13233_15_gram24_right := by decide +kernel

private def box13233_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram24_left.bind (run row13233Orientation.signs 1 0xba84))).map Grid.toRows)
private def box13233_15_gram25_run0 : Option (Grid 12) := box13233_15_gram25_run0Rows.map Grid.ofRows
private theorem box13233_15_gram25_run0_eq : (box13233_15_gram24_left.bind (run row13233Orientation.signs 1 0xba84)) = box13233_15_gram25_run0 := by decide +kernel

private theorem box13233_15_gram25_run : box13233_15_gram24_left.bind (run row13233Orientation.signs 1 0xba84) = box13233_15_gram25_run0 :=
  box13233_15_gram25_run0_eq

def box13233_15_gram25 : Tree 12 := .close 1 0xba84
private theorem box13233_15_gram25_checked : box13233_15_gram25.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram25_run (by decide +kernel)

private theorem box13233_15_gram26_run : box13233_15_gram24_right.bind (run row13233Orientation.signs 0 0x0) = box13233_15_gram24_right :=
  run_from_zero row13233Orientation.signs 0 box13233_15_gram24_right

private def box13233_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram24_right 0 0 8 10 (-58130306024049) false).map Grid.toRows)
private def box13233_15_gram26_left : Option (Grid 12) := box13233_15_gram26_leftRows.map Grid.ofRows
private theorem box13233_15_gram26_left_eq : splitChild? row13233Orientation.signs box13233_15_gram24_right 0 0 8 10 (-58130306024049) false = box13233_15_gram26_left := by decide +kernel

private def box13233_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram24_right 0 0 8 10 (-58130306024049) true).map Grid.toRows)
private def box13233_15_gram26_right : Option (Grid 12) := box13233_15_gram26_rightRows.map Grid.ofRows
private theorem box13233_15_gram26_right_eq : splitChild? row13233Orientation.signs box13233_15_gram24_right 0 0 8 10 (-58130306024049) true = box13233_15_gram26_right := by decide +kernel

private def box13233_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram26_left.bind (run row13233Orientation.signs 4 0xa83181a7a38781a4))).map Grid.toRows)
private def box13233_15_gram27_run0 : Option (Grid 12) := box13233_15_gram27_run0Rows.map Grid.ofRows
private theorem box13233_15_gram27_run0_eq : (box13233_15_gram26_left.bind (run row13233Orientation.signs 4 0xa83181a7a38781a4)) = box13233_15_gram27_run0 := by decide +kernel

private theorem box13233_15_gram27_run : box13233_15_gram26_left.bind (run row13233Orientation.signs 4 0xa83181a7a38781a4) = box13233_15_gram27_run0 :=
  box13233_15_gram27_run0_eq

def box13233_15_gram27 : Tree 12 := .close 4 0xa83181a7a38781a4
private theorem box13233_15_gram27_checked : box13233_15_gram27.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram27_run (by decide +kernel)

private def box13233_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram26_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4))).map Grid.toRows)
private def box13233_15_gram28_run0 : Option (Grid 12) := box13233_15_gram28_run0Rows.map Grid.ofRows
private theorem box13233_15_gram28_run0_eq : (box13233_15_gram26_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4)) = box13233_15_gram28_run0 := by decide +kernel

private theorem box13233_15_gram28_run : box13233_15_gram26_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4) = box13233_15_gram28_run0 :=
  box13233_15_gram28_run0_eq

private def box13233_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram28_run0 0 0 4 8 (132710536105758) false).map Grid.toRows)
private def box13233_15_gram28_left : Option (Grid 12) := box13233_15_gram28_leftRows.map Grid.ofRows
private theorem box13233_15_gram28_left_eq : splitChild? row13233Orientation.signs box13233_15_gram28_run0 0 0 4 8 (132710536105758) false = box13233_15_gram28_left := by decide +kernel

private def box13233_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram28_run0 0 0 4 8 (132710536105758) true).map Grid.toRows)
private def box13233_15_gram28_right : Option (Grid 12) := box13233_15_gram28_rightRows.map Grid.ofRows
private theorem box13233_15_gram28_right_eq : splitChild? row13233Orientation.signs box13233_15_gram28_run0 0 0 4 8 (132710536105758) true = box13233_15_gram28_right := by decide +kernel

private theorem box13233_15_gram29_run : box13233_15_gram28_left.bind (run row13233Orientation.signs 0 0x0) = box13233_15_gram28_left :=
  run_from_zero row13233Orientation.signs 0 box13233_15_gram28_left

private def box13233_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram28_left 0 0 8 10 (-44003338988826) false).map Grid.toRows)
private def box13233_15_gram29_left : Option (Grid 12) := box13233_15_gram29_leftRows.map Grid.ofRows
private theorem box13233_15_gram29_left_eq : splitChild? row13233Orientation.signs box13233_15_gram28_left 0 0 8 10 (-44003338988826) false = box13233_15_gram29_left := by decide +kernel

private def box13233_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram28_left 0 0 8 10 (-44003338988826) true).map Grid.toRows)
private def box13233_15_gram29_right : Option (Grid 12) := box13233_15_gram29_rightRows.map Grid.ofRows
private theorem box13233_15_gram29_right_eq : splitChild? row13233Orientation.signs box13233_15_gram28_left 0 0 8 10 (-44003338988826) true = box13233_15_gram29_right := by decide +kernel

private def box13233_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram29_left.bind (run row13233Orientation.signs 4 0x81a3a831a38781a4))).map Grid.toRows)
private def box13233_15_gram30_run0 : Option (Grid 12) := box13233_15_gram30_run0Rows.map Grid.ofRows
private theorem box13233_15_gram30_run0_eq : (box13233_15_gram29_left.bind (run row13233Orientation.signs 4 0x81a3a831a38781a4)) = box13233_15_gram30_run0 := by decide +kernel

private theorem box13233_15_gram30_run : box13233_15_gram29_left.bind (run row13233Orientation.signs 4 0x81a3a831a38781a4) = box13233_15_gram30_run0 :=
  box13233_15_gram30_run0_eq

def box13233_15_gram30 : Tree 12 := .close 4 0x81a3a831a38781a4
private theorem box13233_15_gram30_checked : box13233_15_gram30.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram30_run (by decide +kernel)

private def box13233_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram29_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_15_gram31_run0 : Option (Grid 12) := box13233_15_gram31_run0Rows.map Grid.ofRows
private theorem box13233_15_gram31_run0_eq : (box13233_15_gram29_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_15_gram31_run0 := by decide +kernel

private theorem box13233_15_gram31_run : box13233_15_gram29_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_15_gram31_run0 :=
  box13233_15_gram31_run0_eq

private def box13233_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram31_run0 0 0 4 8 (122095030863526) false).map Grid.toRows)
private def box13233_15_gram31_left : Option (Grid 12) := box13233_15_gram31_leftRows.map Grid.ofRows
private theorem box13233_15_gram31_left_eq : splitChild? row13233Orientation.signs box13233_15_gram31_run0 0 0 4 8 (122095030863526) false = box13233_15_gram31_left := by decide +kernel

private def box13233_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_15_gram31_run0 0 0 4 8 (122095030863526) true).map Grid.toRows)
private def box13233_15_gram31_right : Option (Grid 12) := box13233_15_gram31_rightRows.map Grid.ofRows
private theorem box13233_15_gram31_right_eq : splitChild? row13233Orientation.signs box13233_15_gram31_run0 0 0 4 8 (122095030863526) true = box13233_15_gram31_right := by decide +kernel

private def box13233_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram31_left.bind (run row13233Orientation.signs 32 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a14231403121304310321021a9b6a864a842a8a296928651b4b194918481a38143403182a0431086b9b6a8a2969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a491a4a984))).map Grid.toRows)
private def box13233_15_gram32_run0 : Option (Grid 12) := box13233_15_gram32_run0Rows.map Grid.ofRows
private theorem box13233_15_gram32_run0_eq : (box13233_15_gram31_left.bind (run row13233Orientation.signs 32 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a14231403121304310321021a9b6a864a842a8a296928651b4b194918481a38143403182a0431086b9b6a8a2969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a491a4a984)) = box13233_15_gram32_run0 := by decide +kernel

private def box13233_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram32_run0.bind (run row13233Orientation.signs 32 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a142314031213043103210))).map Grid.toRows)
private def box13233_15_gram32_run32 : Option (Grid 12) := box13233_15_gram32_run32Rows.map Grid.ofRows
private theorem box13233_15_gram32_run32_eq : (box13233_15_gram32_run0.bind (run row13233Orientation.signs 32 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a142314031213043103210)) = box13233_15_gram32_run32 := by decide +kernel

private def box13233_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram32_run32.bind (run row13233Orientation.signs 7 0xb15454b3b14351b243a2b352b152))).map Grid.toRows)
private def box13233_15_gram32_run64 : Option (Grid 12) := box13233_15_gram32_run64Rows.map Grid.ofRows
private theorem box13233_15_gram32_run64_eq : (box13233_15_gram32_run32.bind (run row13233Orientation.signs 7 0xb15454b3b14351b243a2b352b152)) = box13233_15_gram32_run64 := by decide +kernel

private theorem box13233_15_gram32_run : box13233_15_gram31_left.bind (run row13233Orientation.signs 71 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a14231403121304310321021a9b6a864a842a8a296928651b4b194918481a38143403182a0431086b9b6a8a2969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a491a4a984) = box13233_15_gram32_run64 :=
  run_from_eq row13233Orientation.signs 32 39 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a14231403121304310321021a9b6a864a842a8a296928651b4b194918481a38143403182a0431086b9b6a8a2969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a491a4a984 box13233_15_gram32_run0_eq (run_from_eq row13233Orientation.signs 32 7 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a142314031213043103210 box13233_15_gram32_run32_eq (box13233_15_gram32_run64_eq))

def box13233_15_gram32 : Tree 12 := .close 71 0xb15454b3b14351b243a2b352b152a342514254325132b341423143212130321042a821a8b296a29682b592a45483b253b34142313240213043103210b296a296429692a14231403121304310321021a9b6a864a842a8a296928651b4b194918481a38143403182a0431086b9b6a8a2969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a491a4a984
private theorem box13233_15_gram32_checked : box13233_15_gram32.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box13233_15_gram32_run (by decide +kernel)

private def box13233_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram31_right.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4a031403182a032a0431054ba86b9b6a8a2969286a086a5b4a0846084a041403154ba86b964a9b7a8b3a853a843a8a58792a64385b9a4b8a481a4a984a5847584))).map Grid.toRows)
private def box13233_15_gram33_run0 : Option (Grid 12) := box13233_15_gram33_run0Rows.map Grid.ofRows
private theorem box13233_15_gram33_run0_eq : (box13233_15_gram31_right.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4a031403182a032a0431054ba86b9b6a8a2969286a086a5b4a0846084a041403154ba86b964a9b7a8b3a853a843a8a58792a64385b9a4b8a481a4a984a5847584)) = box13233_15_gram33_run0 := by decide +kernel

private def box13233_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram33_run0.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4))).map Grid.toRows)
private def box13233_15_gram33_run32 : Option (Grid 12) := box13233_15_gram33_run32Rows.map Grid.ofRows
private theorem box13233_15_gram33_run32_eq : (box13233_15_gram33_run0.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4)) = box13233_15_gram33_run32 := by decide +kernel

private def box13233_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram33_run32.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130))).map Grid.toRows)
private def box13233_15_gram33_run64 : Option (Grid 12) := box13233_15_gram33_run64Rows.map Grid.ofRows
private theorem box13233_15_gram33_run64_eq : (box13233_15_gram33_run32.bind (run row13233Orientation.signs 32 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130)) = box13233_15_gram33_run64 := by decide +kernel

private def box13233_15_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram33_run64.bind (run row13233Orientation.signs 13 0x5432329193414231432121309310321054ba219742b532b57285))).map Grid.toRows)
private def box13233_15_gram33_run96 : Option (Grid 12) := box13233_15_gram33_run96Rows.map Grid.ofRows
private theorem box13233_15_gram33_run96_eq : (box13233_15_gram33_run64.bind (run row13233Orientation.signs 13 0x5432329193414231432121309310321054ba219742b532b57285)) = box13233_15_gram33_run96 := by decide +kernel

private theorem box13233_15_gram33_run : box13233_15_gram31_right.bind (run row13233Orientation.signs 109 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4a031403182a032a0431054ba86b9b6a8a2969286a086a5b4a0846084a041403154ba86b964a9b7a8b3a853a843a8a58792a64385b9a4b8a481a4a984a5847584) = box13233_15_gram33_run96 :=
  run_from_eq row13233Orientation.signs 32 77 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4a031403182a032a0431054ba86b9b6a8a2969286a086a5b4a0846084a041403154ba86b964a9b7a8b3a853a843a8a58792a64385b9a4b8a481a4a984a5847584 box13233_15_gram33_run0_eq (run_from_eq row13233Orientation.signs 32 45 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4 box13233_15_gram33_run32_eq (run_from_eq row13233Orientation.signs 32 13 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130 box13233_15_gram33_run64_eq (box13233_15_gram33_run96_eq)))

def box13233_15_gram33 : Tree 12 := .close 109 0x5432329193414231432121309310321054ba219742b532b572858265a5b49184908482a381a380a391629062a532653272a19261b3414031a321432121306120321054ba63b961a82197b296a296429672b5718392a172a12130612032102197b296a29692867285a5b491a4b194a1949384918482a381a3814372a132a02130431054ba86b9b6a865a864a863a8a29682969286a0867285a5b4a031403182a032a0431054ba86b9b6a8a2969286a086a5b4a0846084a041403154ba86b964a9b7a8b3a853a843a8a58792a64385b9a4b8a481a4a984a5847584
private theorem box13233_15_gram33_checked : box13233_15_gram33.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram33_run (by decide +kernel)

def box13233_15_gram31 : Tree 12 := .split 1 0xa387 4 8 (122095030863526) box13233_15_gram32 box13233_15_gram33
private theorem box13233_15_gram31_checked : box13233_15_gram31.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram31_run box13233_15_gram31_left_eq box13233_15_gram31_right_eq box13233_15_gram32_checked box13233_15_gram33_checked

def box13233_15_gram29 : Tree 12 := .split 0 0x0 8 10 (-44003338988826) box13233_15_gram30 box13233_15_gram31
private theorem box13233_15_gram29_checked : box13233_15_gram29.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box13233_15_gram29_run box13233_15_gram29_left_eq box13233_15_gram29_right_eq box13233_15_gram30_checked box13233_15_gram31_checked

private def box13233_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram28_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a4938453845084a8545043b3414031431054ba4385a5b44031431054ba4385a5b44031431054ba4385a5b4403163bab1a754874387b3854385b8a481a4b784a5847584))).map Grid.toRows)
private def box13233_15_gram34_run0 : Option (Grid 12) := box13233_15_gram34_run0Rows.map Grid.ofRows
private theorem box13233_15_gram34_run0_eq : (box13233_15_gram28_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a4938453845084a8545043b3414031431054ba4385a5b44031431054ba4385a5b44031431054ba4385a5b4403163bab1a754874387b3854385b8a481a4b784a5847584)) = box13233_15_gram34_run0 := by decide +kernel

private def box13233_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_15_gram34_run0.bind (run row13233Orientation.signs 30 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a49384))).map Grid.toRows)
private def box13233_15_gram34_run32 : Option (Grid 12) := box13233_15_gram34_run32Rows.map Grid.ofRows
private theorem box13233_15_gram34_run32_eq : (box13233_15_gram34_run0.bind (run row13233Orientation.signs 30 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a49384)) = box13233_15_gram34_run32 := by decide +kernel

private theorem box13233_15_gram34_run : box13233_15_gram28_right.bind (run row13233Orientation.signs 62 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a4938453845084a8545043b3414031431054ba4385a5b44031431054ba4385a5b44031431054ba4385a5b4403163bab1a754874387b3854385b8a481a4b784a5847584) = box13233_15_gram34_run32 :=
  run_from_eq row13233Orientation.signs 32 30 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a4938453845084a8545043b3414031431054ba4385a5b44031431054ba4385a5b44031431054ba4385a5b4403163bab1a754874387b3854385b8a481a4b784a5847584 box13233_15_gram34_run0_eq (box13233_15_gram34_run32_eq)

def box13233_15_gram34 : Tree 12 := .close 62 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b8a54385a5b4b8a4938453845084a8545043b3414031431054ba4385a5b44031431054ba4385a5b44031431054ba4385a5b4403163bab1a754874387b3854385b8a481a4b784a5847584
private theorem box13233_15_gram34_checked : box13233_15_gram34.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box13233_15_gram34_run (by decide +kernel)

def box13233_15_gram28 : Tree 12 := .split 3 0x84bab385b8a4 4 8 (132710536105758) box13233_15_gram29 box13233_15_gram34
private theorem box13233_15_gram28_checked : box13233_15_gram28.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram28_run box13233_15_gram28_left_eq box13233_15_gram28_right_eq box13233_15_gram29_checked box13233_15_gram34_checked

def box13233_15_gram26 : Tree 12 := .split 0 0x0 8 10 (-58130306024049) box13233_15_gram27 box13233_15_gram28
private theorem box13233_15_gram26_checked : box13233_15_gram26.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram26_run box13233_15_gram26_left_eq box13233_15_gram26_right_eq box13233_15_gram27_checked box13233_15_gram28_checked

def box13233_15_gram24 : Tree 12 := .split 1 0x5487 8 10 (-86384240094495) box13233_15_gram25 box13233_15_gram26
private theorem box13233_15_gram24_checked : box13233_15_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_15_gram24_run box13233_15_gram24_left_eq box13233_15_gram24_right_eq box13233_15_gram25_checked box13233_15_gram26_checked

def box13233_15_gram0 : Tree 12 := .split 8 0x213032102130321021303210a9b69174 4 8 (111479525621294) box13233_15_gram1 box13233_15_gram24
private theorem box13233_15_gram0_checked : box13233_15_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_15_start = true :=
  Tree.checkToFrom_split_eq box13233_15_gram0_run box13233_15_gram0_left_eq box13233_15_gram0_right_eq box13233_15_gram1_checked box13233_15_gram24_checked

def box13233_15 : CoherenceTree 12 := .box box13233_15_gram0

theorem box13233_15_checked : box13233_15.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13233_15_gram0)
    box13233_15_start_eq box13233_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
