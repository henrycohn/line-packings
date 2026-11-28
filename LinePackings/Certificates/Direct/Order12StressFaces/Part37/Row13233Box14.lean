module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13233_14_start : Option (Grid 12) := box13233_14_startRows.map Grid.ofRows
private theorem box13233_14_start_eq : (some (angleStart row13233Pattern row13233Cuts (208959985835573, 209329421742506))) = box13233_14_start := by decide +kernel

private def box13233_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210))).map Grid.toRows)
private def box13233_14_gram0_run0 : Option (Grid 12) := box13233_14_gram0_run0Rows.map Grid.ofRows
private theorem box13233_14_gram0_run0_eq : (box13233_14_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210)) = box13233_14_gram0_run0 := by decide +kernel

private theorem box13233_14_gram0_run : box13233_14_start.bind (run row13233Orientation.signs 4 0xa9b6917421303210) = box13233_14_gram0_run0 :=
  box13233_14_gram0_run0_eq

private def box13233_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram0_run0 0 0 4 8 (111912034337225) false).map Grid.toRows)
private def box13233_14_gram0_left : Option (Grid 12) := box13233_14_gram0_leftRows.map Grid.ofRows
private theorem box13233_14_gram0_left_eq : splitChild? row13233Orientation.signs box13233_14_gram0_run0 0 0 4 8 (111912034337225) false = box13233_14_gram0_left := by decide +kernel

private def box13233_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram0_run0 0 0 4 8 (111912034337225) true).map Grid.toRows)
private def box13233_14_gram0_right : Option (Grid 12) := box13233_14_gram0_rightRows.map Grid.ofRows
private theorem box13233_14_gram0_right_eq : splitChild? row13233Orientation.signs box13233_14_gram0_run0 0 0 4 8 (111912034337225) true = box13233_14_gram0_right := by decide +kernel

private theorem box13233_14_gram1_run : box13233_14_gram0_left.bind (run row13233Orientation.signs 0 0x0) = box13233_14_gram0_left :=
  run_from_zero row13233Orientation.signs 0 box13233_14_gram0_left

private def box13233_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram0_left 0 0 8 10 (-104845622248727) false).map Grid.toRows)
private def box13233_14_gram1_left : Option (Grid 12) := box13233_14_gram1_leftRows.map Grid.ofRows
private theorem box13233_14_gram1_left_eq : splitChild? row13233Orientation.signs box13233_14_gram0_left 0 0 8 10 (-104845622248727) false = box13233_14_gram1_left := by decide +kernel

private def box13233_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram0_left 0 0 8 10 (-104845622248727) true).map Grid.toRows)
private def box13233_14_gram1_right : Option (Grid 12) := box13233_14_gram1_rightRows.map Grid.ofRows
private theorem box13233_14_gram1_right_eq : splitChild? row13233Orientation.signs box13233_14_gram0_left 0 0 8 10 (-104845622248727) true = box13233_14_gram1_right := by decide +kernel

private def box13233_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_14_gram2_run0 : Option (Grid 12) := box13233_14_gram2_run0Rows.map Grid.ofRows
private theorem box13233_14_gram2_run0_eq : (box13233_14_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_14_gram2_run0 := by decide +kernel

private theorem box13233_14_gram2_run : box13233_14_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_14_gram2_run0 :=
  box13233_14_gram2_run0_eq

def box13233_14_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_14_gram2_checked : box13233_14_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram2_run (by decide +kernel)

private theorem box13233_14_gram3_run : box13233_14_gram1_right.bind (run row13233Orientation.signs 0 0x0) = box13233_14_gram1_right :=
  run_from_zero row13233Orientation.signs 0 box13233_14_gram1_right

private def box13233_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram1_right 0 0 4 8 (70345198297967) false).map Grid.toRows)
private def box13233_14_gram3_left : Option (Grid 12) := box13233_14_gram3_leftRows.map Grid.ofRows
private theorem box13233_14_gram3_left_eq : splitChild? row13233Orientation.signs box13233_14_gram1_right 0 0 4 8 (70345198297967) false = box13233_14_gram3_left := by decide +kernel

private def box13233_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram1_right 0 0 4 8 (70345198297967) true).map Grid.toRows)
private def box13233_14_gram3_right : Option (Grid 12) := box13233_14_gram3_rightRows.map Grid.ofRows
private theorem box13233_14_gram3_right_eq : splitChild? row13233Orientation.signs box13233_14_gram1_right 0 0 4 8 (70345198297967) true = box13233_14_gram3_right := by decide +kernel

private def box13233_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram3_left.bind (run row13233Orientation.signs 12 0x837443104031438774834310403143104031431040314387))).map Grid.toRows)
private def box13233_14_gram4_run0 : Option (Grid 12) := box13233_14_gram4_run0Rows.map Grid.ofRows
private theorem box13233_14_gram4_run0_eq : (box13233_14_gram3_left.bind (run row13233Orientation.signs 12 0x837443104031438774834310403143104031431040314387)) = box13233_14_gram4_run0 := by decide +kernel

private theorem box13233_14_gram4_run : box13233_14_gram3_left.bind (run row13233Orientation.signs 12 0x837443104031438774834310403143104031431040314387) = box13233_14_gram4_run0 :=
  box13233_14_gram4_run0_eq

def box13233_14_gram4 : Tree 12 := .close 12 0x837443104031438774834310403143104031431040314387
private theorem box13233_14_gram4_checked : box13233_14_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram4_run (by decide +kernel)

private def box13233_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram3_right.bind (run row13233Orientation.signs 2 0x40314387))).map Grid.toRows)
private def box13233_14_gram5_run0 : Option (Grid 12) := box13233_14_gram5_run0Rows.map Grid.ofRows
private theorem box13233_14_gram5_run0_eq : (box13233_14_gram3_right.bind (run row13233Orientation.signs 2 0x40314387)) = box13233_14_gram5_run0 := by decide +kernel

private theorem box13233_14_gram5_run : box13233_14_gram3_right.bind (run row13233Orientation.signs 2 0x40314387) = box13233_14_gram5_run0 :=
  box13233_14_gram5_run0_eq

private def box13233_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram5_run0 0 0 8 10 (-66811992253719) false).map Grid.toRows)
private def box13233_14_gram5_left : Option (Grid 12) := box13233_14_gram5_leftRows.map Grid.ofRows
private theorem box13233_14_gram5_left_eq : splitChild? row13233Orientation.signs box13233_14_gram5_run0 0 0 8 10 (-66811992253719) false = box13233_14_gram5_left := by decide +kernel

private def box13233_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram5_run0 0 0 8 10 (-66811992253719) true).map Grid.toRows)
private def box13233_14_gram5_right : Option (Grid 12) := box13233_14_gram5_rightRows.map Grid.ofRows
private theorem box13233_14_gram5_right_eq : splitChild? row13233Orientation.signs box13233_14_gram5_run0 0 0 8 10 (-66811992253719) true = box13233_14_gram5_right := by decide +kernel

private def box13233_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram5_left.bind (run row13233Orientation.signs 6 0xa230a031a387a04140314310))).map Grid.toRows)
private def box13233_14_gram6_run0 : Option (Grid 12) := box13233_14_gram6_run0Rows.map Grid.ofRows
private theorem box13233_14_gram6_run0_eq : (box13233_14_gram5_left.bind (run row13233Orientation.signs 6 0xa230a031a387a04140314310)) = box13233_14_gram6_run0 := by decide +kernel

private theorem box13233_14_gram6_run : box13233_14_gram5_left.bind (run row13233Orientation.signs 6 0xa230a031a387a04140314310) = box13233_14_gram6_run0 :=
  box13233_14_gram6_run0_eq

private def box13233_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram6_run0 0 0 4 8 (91128616317596) false).map Grid.toRows)
private def box13233_14_gram6_left : Option (Grid 12) := box13233_14_gram6_leftRows.map Grid.ofRows
private theorem box13233_14_gram6_left_eq : splitChild? row13233Orientation.signs box13233_14_gram6_run0 0 0 4 8 (91128616317596) false = box13233_14_gram6_left := by decide +kernel

private def box13233_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram6_run0 0 0 4 8 (91128616317596) true).map Grid.toRows)
private def box13233_14_gram6_right : Option (Grid 12) := box13233_14_gram6_rightRows.map Grid.ofRows
private theorem box13233_14_gram6_right_eq : splitChild? row13233Orientation.signs box13233_14_gram6_run0 0 0 4 8 (91128616317596) true = box13233_14_gram6_right := by decide +kernel

private def box13233_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram6_left.bind (run row13233Orientation.signs 8 0x80414031431081a781a3814340314387))).map Grid.toRows)
private def box13233_14_gram7_run0 : Option (Grid 12) := box13233_14_gram7_run0Rows.map Grid.ofRows
private theorem box13233_14_gram7_run0_eq : (box13233_14_gram6_left.bind (run row13233Orientation.signs 8 0x80414031431081a781a3814340314387)) = box13233_14_gram7_run0 := by decide +kernel

private theorem box13233_14_gram7_run : box13233_14_gram6_left.bind (run row13233Orientation.signs 8 0x80414031431081a781a3814340314387) = box13233_14_gram7_run0 :=
  box13233_14_gram7_run0_eq

def box13233_14_gram7 : Tree 12 := .close 8 0x80414031431081a781a3814340314387
private theorem box13233_14_gram7_checked : box13233_14_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram7_run (by decide +kernel)

private def box13233_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram6_right.bind (run row13233Orientation.signs 29 0x321032a621a3a263a2302130321063b9b3a863a86398b3a7938421a3a25393a1b34132a04310b1a9b7a840a84387a285b8a491a4a984a584a084))).map Grid.toRows)
private def box13233_14_gram8_run0 : Option (Grid 12) := box13233_14_gram8_run0Rows.map Grid.ofRows
private theorem box13233_14_gram8_run0_eq : (box13233_14_gram6_right.bind (run row13233Orientation.signs 29 0x321032a621a3a263a2302130321063b9b3a863a86398b3a7938421a3a25393a1b34132a04310b1a9b7a840a84387a285b8a491a4a984a584a084)) = box13233_14_gram8_run0 := by decide +kernel

private theorem box13233_14_gram8_run : box13233_14_gram6_right.bind (run row13233Orientation.signs 29 0x321032a621a3a263a2302130321063b9b3a863a86398b3a7938421a3a25393a1b34132a04310b1a9b7a840a84387a285b8a491a4a984a584a084) = box13233_14_gram8_run0 :=
  box13233_14_gram8_run0_eq

def box13233_14_gram8 : Tree 12 := .close 29 0x321032a621a3a263a2302130321063b9b3a863a86398b3a7938421a3a25393a1b34132a04310b1a9b7a840a84387a285b8a491a4a984a584a084
private theorem box13233_14_gram8_checked : box13233_14_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box13233_14_gram8_run (by decide +kernel)

def box13233_14_gram6 : Tree 12 := .split 6 0xa230a031a387a04140314310 4 8 (91128616317596) box13233_14_gram7 box13233_14_gram8
private theorem box13233_14_gram6_checked : box13233_14_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box13233_14_gram6_run box13233_14_gram6_left_eq box13233_14_gram6_right_eq box13233_14_gram7_checked box13233_14_gram8_checked

private def box13233_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram5_right.bind (run row13233Orientation.signs 1 0x9041))).map Grid.toRows)
private def box13233_14_gram9_run0 : Option (Grid 12) := box13233_14_gram9_run0Rows.map Grid.ofRows
private theorem box13233_14_gram9_run0_eq : (box13233_14_gram5_right.bind (run row13233Orientation.signs 1 0x9041)) = box13233_14_gram9_run0 := by decide +kernel

private theorem box13233_14_gram9_run : box13233_14_gram5_right.bind (run row13233Orientation.signs 1 0x9041) = box13233_14_gram9_run0 :=
  box13233_14_gram9_run0_eq

private def box13233_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram9_run0 0 0 4 8 (91128616317596) false).map Grid.toRows)
private def box13233_14_gram9_left : Option (Grid 12) := box13233_14_gram9_leftRows.map Grid.ofRows
private theorem box13233_14_gram9_left_eq : splitChild? row13233Orientation.signs box13233_14_gram9_run0 0 0 4 8 (91128616317596) false = box13233_14_gram9_left := by decide +kernel

private def box13233_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram9_run0 0 0 4 8 (91128616317596) true).map Grid.toRows)
private def box13233_14_gram9_right : Option (Grid 12) := box13233_14_gram9_rightRows.map Grid.ofRows
private theorem box13233_14_gram9_right_eq : splitChild? row13233Orientation.signs box13233_14_gram9_run0 0 0 4 8 (91128616317596) true = box13233_14_gram9_right := by decide +kernel

private def box13233_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram9_left.bind (run row13233Orientation.signs 32 0x4387a08490847084748380434031431043877483403143104387a0b474834031431043877483403143104387748340314310403143104387748340314310b0414031431040314387))).map Grid.toRows)
private def box13233_14_gram10_run0 : Option (Grid 12) := box13233_14_gram10_run0Rows.map Grid.ofRows
private theorem box13233_14_gram10_run0_eq : (box13233_14_gram9_left.bind (run row13233Orientation.signs 32 0x4387a08490847084748380434031431043877483403143104387a0b474834031431043877483403143104387748340314310403143104387748340314310b0414031431040314387)) = box13233_14_gram10_run0 := by decide +kernel

private def box13233_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram10_run0.bind (run row13233Orientation.signs 4 0x4387a08490847084))).map Grid.toRows)
private def box13233_14_gram10_run32 : Option (Grid 12) := box13233_14_gram10_run32Rows.map Grid.ofRows
private theorem box13233_14_gram10_run32_eq : (box13233_14_gram10_run0.bind (run row13233Orientation.signs 4 0x4387a08490847084)) = box13233_14_gram10_run32 := by decide +kernel

private theorem box13233_14_gram10_run : box13233_14_gram9_left.bind (run row13233Orientation.signs 36 0x4387a08490847084748380434031431043877483403143104387a0b474834031431043877483403143104387748340314310403143104387748340314310b0414031431040314387) = box13233_14_gram10_run32 :=
  run_from_eq row13233Orientation.signs 32 4 0x4387a08490847084748380434031431043877483403143104387a0b474834031431043877483403143104387748340314310403143104387748340314310b0414031431040314387 box13233_14_gram10_run0_eq (box13233_14_gram10_run32_eq)

private def box13233_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram10_run32 0 0 8 10 (-47795177256215) false).map Grid.toRows)
private def box13233_14_gram10_left : Option (Grid 12) := box13233_14_gram10_leftRows.map Grid.ofRows
private theorem box13233_14_gram10_left_eq : splitChild? row13233Orientation.signs box13233_14_gram10_run32 0 0 8 10 (-47795177256215) false = box13233_14_gram10_left := by decide +kernel

private def box13233_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram10_run32 0 0 8 10 (-47795177256215) true).map Grid.toRows)
private def box13233_14_gram10_right : Option (Grid 12) := box13233_14_gram10_rightRows.map Grid.ofRows
private theorem box13233_14_gram10_right_eq : splitChild? row13233Orientation.signs box13233_14_gram10_run32 0 0 8 10 (-47795177256215) true = box13233_14_gram10_right := by decide +kernel

private def box13233_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram10_left.bind (run row13233Orientation.signs 2 0x83a7a384))).map Grid.toRows)
private def box13233_14_gram11_run0 : Option (Grid 12) := box13233_14_gram11_run0Rows.map Grid.ofRows
private theorem box13233_14_gram11_run0_eq : (box13233_14_gram10_left.bind (run row13233Orientation.signs 2 0x83a7a384)) = box13233_14_gram11_run0 := by decide +kernel

private theorem box13233_14_gram11_run : box13233_14_gram10_left.bind (run row13233Orientation.signs 2 0x83a7a384) = box13233_14_gram11_run0 :=
  box13233_14_gram11_run0_eq

def box13233_14_gram11 : Tree 12 := .close 2 0x83a7a384
private theorem box13233_14_gram11_checked : box13233_14_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram11_run (by decide +kernel)

private def box13233_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram10_right.bind (run row13233Orientation.signs 27 0x97217290213072103210219792a6978491847084a97491747483814372a0a23072307130a387a296a984a084804370434031a9804310))).map Grid.toRows)
private def box13233_14_gram12_run0 : Option (Grid 12) := box13233_14_gram12_run0Rows.map Grid.ofRows
private theorem box13233_14_gram12_run0_eq : (box13233_14_gram10_right.bind (run row13233Orientation.signs 27 0x97217290213072103210219792a6978491847084a97491747483814372a0a23072307130a387a296a984a084804370434031a9804310)) = box13233_14_gram12_run0 := by decide +kernel

private theorem box13233_14_gram12_run : box13233_14_gram10_right.bind (run row13233Orientation.signs 27 0x97217290213072103210219792a6978491847084a97491747483814372a0a23072307130a387a296a984a084804370434031a9804310) = box13233_14_gram12_run0 :=
  box13233_14_gram12_run0_eq

def box13233_14_gram12 : Tree 12 := .close 27 0x97217290213072103210219792a6978491847084a97491747483814372a0a23072307130a387a296a984a084804370434031a9804310
private theorem box13233_14_gram12_checked : box13233_14_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box13233_14_gram12_run (by decide +kernel)

def box13233_14_gram10 : Tree 12 := .split 36 0x4387a08490847084748380434031431043877483403143104387a0b474834031431043877483403143104387748340314310403143104387748340314310b0414031431040314387 8 10 (-47795177256215) box13233_14_gram11 box13233_14_gram12
private theorem box13233_14_gram10_checked : box13233_14_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box13233_14_gram10_run box13233_14_gram10_left_eq box13233_14_gram10_right_eq box13233_14_gram11_checked box13233_14_gram12_checked

private def box13233_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram9_right.bind (run row13233Orientation.signs 4 0xa041403164a84387))).map Grid.toRows)
private def box13233_14_gram13_run0 : Option (Grid 12) := box13233_14_gram13_run0Rows.map Grid.ofRows
private theorem box13233_14_gram13_run0_eq : (box13233_14_gram9_right.bind (run row13233Orientation.signs 4 0xa041403164a84387)) = box13233_14_gram13_run0 := by decide +kernel

private theorem box13233_14_gram13_run : box13233_14_gram9_right.bind (run row13233Orientation.signs 4 0xa041403164a84387) = box13233_14_gram13_run0 :=
  box13233_14_gram13_run0_eq

private def box13233_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram13_run0 0 0 8 10 (-47795177256215) false).map Grid.toRows)
private def box13233_14_gram13_left : Option (Grid 12) := box13233_14_gram13_leftRows.map Grid.ofRows
private theorem box13233_14_gram13_left_eq : splitChild? row13233Orientation.signs box13233_14_gram13_run0 0 0 8 10 (-47795177256215) false = box13233_14_gram13_left := by decide +kernel

private def box13233_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram13_run0 0 0 8 10 (-47795177256215) true).map Grid.toRows)
private def box13233_14_gram13_right : Option (Grid 12) := box13233_14_gram13_rightRows.map Grid.ofRows
private theorem box13233_14_gram13_right_eq : splitChild? row13233Orientation.signs box13233_14_gram13_run0 0 0 8 10 (-47795177256215) true = box13233_14_gram13_right := by decide +kernel

private def box13233_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram13_left.bind (run row13233Orientation.signs 9 0x8431431081a34031431043a8a38740314310))).map Grid.toRows)
private def box13233_14_gram14_run0 : Option (Grid 12) := box13233_14_gram14_run0Rows.map Grid.ofRows
private theorem box13233_14_gram14_run0_eq : (box13233_14_gram13_left.bind (run row13233Orientation.signs 9 0x8431431081a34031431043a8a38740314310)) = box13233_14_gram14_run0 := by decide +kernel

private theorem box13233_14_gram14_run : box13233_14_gram13_left.bind (run row13233Orientation.signs 9 0x8431431081a34031431043a8a38740314310) = box13233_14_gram14_run0 :=
  box13233_14_gram14_run0_eq

def box13233_14_gram14 : Tree 12 := .close 9 0x8431431081a34031431043a8a38740314310
private theorem box13233_14_gram14_checked : box13233_14_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram14_run (by decide +kernel)

private def box13233_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram13_right.bind (run row13233Orientation.signs 6 0x4031431043a8a38740314310))).map Grid.toRows)
private def box13233_14_gram15_run0 : Option (Grid 12) := box13233_14_gram15_run0Rows.map Grid.ofRows
private theorem box13233_14_gram15_run0_eq : (box13233_14_gram13_right.bind (run row13233Orientation.signs 6 0x4031431043a8a38740314310)) = box13233_14_gram15_run0 := by decide +kernel

private theorem box13233_14_gram15_run : box13233_14_gram13_right.bind (run row13233Orientation.signs 6 0x4031431043a8a38740314310) = box13233_14_gram15_run0 :=
  box13233_14_gram15_run0_eq

private def box13233_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram15_run0 0 0 4 8 (101520325327410) false).map Grid.toRows)
private def box13233_14_gram15_left : Option (Grid 12) := box13233_14_gram15_leftRows.map Grid.ofRows
private theorem box13233_14_gram15_left_eq : splitChild? row13233Orientation.signs box13233_14_gram15_run0 0 0 4 8 (101520325327410) false = box13233_14_gram15_left := by decide +kernel

private def box13233_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram15_run0 0 0 4 8 (101520325327410) true).map Grid.toRows)
private def box13233_14_gram15_right : Option (Grid 12) := box13233_14_gram15_rightRows.map Grid.ofRows
private theorem box13233_14_gram15_right_eq : splitChild? row13233Orientation.signs box13233_14_gram15_run0 0 0 4 8 (101520325327410) true = box13233_14_gram15_right := by decide +kernel

private def box13233_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram15_left.bind (run row13233Orientation.signs 32 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a094748340314310438790a6a094748340314310438790a6a0846084748380434031431043877483403143104031431086b964b964a94387b9a4b8a48694a98440314310))).map Grid.toRows)
private def box13233_14_gram16_run0 : Option (Grid 12) := box13233_14_gram16_run0Rows.map Grid.ofRows
private theorem box13233_14_gram16_run0_eq : (box13233_14_gram15_left.bind (run row13233Orientation.signs 32 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a094748340314310438790a6a094748340314310438790a6a0846084748380434031431043877483403143104031431086b964b964a94387b9a4b8a48694a98440314310)) = box13233_14_gram16_run0 := by decide +kernel

private def box13233_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram16_run0.bind (run row13233Orientation.signs 25 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a0947483))).map Grid.toRows)
private def box13233_14_gram16_run32 : Option (Grid 12) := box13233_14_gram16_run32Rows.map Grid.ofRows
private theorem box13233_14_gram16_run32_eq : (box13233_14_gram16_run0.bind (run row13233Orientation.signs 25 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a0947483)) = box13233_14_gram16_run32 := by decide +kernel

private theorem box13233_14_gram16_run : box13233_14_gram15_left.bind (run row13233Orientation.signs 57 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a094748340314310438790a6a094748340314310438790a6a0846084748380434031431043877483403143104031431086b964b964a94387b9a4b8a48694a98440314310) = box13233_14_gram16_run32 :=
  run_from_eq row13233Orientation.signs 32 25 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a094748340314310438790a6a094748340314310438790a6a0846084748380434031431043877483403143104031431086b964b964a94387b9a4b8a48694a98440314310 box13233_14_gram16_run0_eq (box13233_14_gram16_run32_eq)

def box13233_14_gram16 : Tree 12 := .close 57 0x80747083704340314310409890a6a0948094a084804340314310438790a6a094a0847483804340314310438790a6a094748340314310438790a6a094748340314310438790a6a0846084748380434031431043877483403143104031431086b964b964a94387b9a4b8a48694a98440314310
private theorem box13233_14_gram16_checked : box13233_14_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram16_run (by decide +kernel)

private def box13233_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram15_right.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a384804392a1403121304310403132a04310a086a384a084608480434031431064a8a2969286918481a381434031431086b964b943a892a6b9a4b8a48694a98440314310))).map Grid.toRows)
private def box13233_14_gram17_run0 : Option (Grid 12) := box13233_14_gram17_run0Rows.map Grid.ofRows
private theorem box13233_14_gram17_run0_eq : (box13233_14_gram15_right.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a384804392a1403121304310403132a04310a086a384a084608480434031431064a8a2969286918481a381434031431086b964b943a892a6b9a4b8a48694a98440314310)) = box13233_14_gram17_run0 := by decide +kernel

private def box13233_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram17_run0.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a3848043))).map Grid.toRows)
private def box13233_14_gram17_run32 : Option (Grid 12) := box13233_14_gram17_run32Rows.map Grid.ofRows
private theorem box13233_14_gram17_run32_eq : (box13233_14_gram17_run0.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a3848043)) = box13233_14_gram17_run32 := by decide +kernel

private theorem box13233_14_gram17_run : box13233_14_gram15_right.bind (run row13233Orientation.signs 64 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a384804392a1403121304310403132a04310a086a384a084608480434031431064a8a2969286918481a381434031431086b964b943a892a6b9a4b8a48694a98440314310) = box13233_14_gram17_run32 :=
  run_from_eq row13233Orientation.signs 32 32 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a384804392a1403121304310403132a04310a086a384a084608480434031431064a8a2969286918481a381434031431086b964b943a892a6b9a4b8a48694a98440314310 box13233_14_gram17_run0_eq (box13233_14_gram17_run32_eq)

def box13233_14_gram17 : Tree 12 := .close 64 0x42ba42a8a29682b5b28592a482a34231a3212130321042a821a8b296a296429682b592a1b296a296918481a392a1213021a9a29692a132a0a296a086a384804392a1403121304310403132a04310a086a384a084608480434031431064a8a2969286918481a381434031431086b964b943a892a6b9a4b8a48694a98440314310
private theorem box13233_14_gram17_checked : box13233_14_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box13233_14_gram17_run (by decide +kernel)

def box13233_14_gram15 : Tree 12 := .split 6 0x4031431043a8a38740314310 4 8 (101520325327410) box13233_14_gram16 box13233_14_gram17
private theorem box13233_14_gram15_checked : box13233_14_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram15_run box13233_14_gram15_left_eq box13233_14_gram15_right_eq box13233_14_gram16_checked box13233_14_gram17_checked

def box13233_14_gram13 : Tree 12 := .split 4 0xa041403164a84387 8 10 (-47795177256215) box13233_14_gram14 box13233_14_gram15
private theorem box13233_14_gram13_checked : box13233_14_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram13_run box13233_14_gram13_left_eq box13233_14_gram13_right_eq box13233_14_gram14_checked box13233_14_gram15_checked

def box13233_14_gram9 : Tree 12 := .split 1 0x9041 4 8 (91128616317596) box13233_14_gram10 box13233_14_gram13
private theorem box13233_14_gram9_checked : box13233_14_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram9_run box13233_14_gram9_left_eq box13233_14_gram9_right_eq box13233_14_gram10_checked box13233_14_gram13_checked

def box13233_14_gram5 : Tree 12 := .split 2 0x40314387 8 10 (-66811992253719) box13233_14_gram6 box13233_14_gram9
private theorem box13233_14_gram5_checked : box13233_14_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram5_run box13233_14_gram5_left_eq box13233_14_gram5_right_eq box13233_14_gram6_checked box13233_14_gram9_checked

def box13233_14_gram3 : Tree 12 := .split 0 0x0 4 8 (70345198297967) box13233_14_gram4 box13233_14_gram5
private theorem box13233_14_gram3_checked : box13233_14_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram3_run box13233_14_gram3_left_eq box13233_14_gram3_right_eq box13233_14_gram4_checked box13233_14_gram5_checked

def box13233_14_gram1 : Tree 12 := .split 0 0x0 8 10 (-104845622248727) box13233_14_gram2 box13233_14_gram3
private theorem box13233_14_gram1_checked : box13233_14_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_14_gram1_run box13233_14_gram1_left_eq box13233_14_gram1_right_eq box13233_14_gram2_checked box13233_14_gram3_checked

private def box13233_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram0_right.bind (run row13233Orientation.signs 1 0x5487))).map Grid.toRows)
private def box13233_14_gram18_run0 : Option (Grid 12) := box13233_14_gram18_run0Rows.map Grid.ofRows
private theorem box13233_14_gram18_run0_eq : (box13233_14_gram0_right.bind (run row13233Orientation.signs 1 0x5487)) = box13233_14_gram18_run0 := by decide +kernel

private theorem box13233_14_gram18_run : box13233_14_gram0_right.bind (run row13233Orientation.signs 1 0x5487) = box13233_14_gram18_run0 :=
  box13233_14_gram18_run0_eq

private def box13233_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram18_run0 0 0 8 10 (-85775318814658) false).map Grid.toRows)
private def box13233_14_gram18_left : Option (Grid 12) := box13233_14_gram18_leftRows.map Grid.ofRows
private theorem box13233_14_gram18_left_eq : splitChild? row13233Orientation.signs box13233_14_gram18_run0 0 0 8 10 (-85775318814658) false = box13233_14_gram18_left := by decide +kernel

private def box13233_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram18_run0 0 0 8 10 (-85775318814658) true).map Grid.toRows)
private def box13233_14_gram18_right : Option (Grid 12) := box13233_14_gram18_rightRows.map Grid.ofRows
private theorem box13233_14_gram18_right_eq : splitChild? row13233Orientation.signs box13233_14_gram18_run0 0 0 8 10 (-85775318814658) true = box13233_14_gram18_right := by decide +kernel

private def box13233_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram18_left.bind (run row13233Orientation.signs 1 0xba84))).map Grid.toRows)
private def box13233_14_gram19_run0 : Option (Grid 12) := box13233_14_gram19_run0Rows.map Grid.ofRows
private theorem box13233_14_gram19_run0_eq : (box13233_14_gram18_left.bind (run row13233Orientation.signs 1 0xba84)) = box13233_14_gram19_run0 := by decide +kernel

private theorem box13233_14_gram19_run : box13233_14_gram18_left.bind (run row13233Orientation.signs 1 0xba84) = box13233_14_gram19_run0 :=
  box13233_14_gram19_run0_eq

def box13233_14_gram19 : Tree 12 := .close 1 0xba84
private theorem box13233_14_gram19_checked : box13233_14_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram19_run (by decide +kernel)

private theorem box13233_14_gram20_run : box13233_14_gram18_right.bind (run row13233Orientation.signs 0 0x0) = box13233_14_gram18_right :=
  run_from_zero row13233Orientation.signs 0 box13233_14_gram18_right

private def box13233_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram18_right 0 0 8 10 (-57276840536684) false).map Grid.toRows)
private def box13233_14_gram20_left : Option (Grid 12) := box13233_14_gram20_leftRows.map Grid.ofRows
private theorem box13233_14_gram20_left_eq : splitChild? row13233Orientation.signs box13233_14_gram18_right 0 0 8 10 (-57276840536684) false = box13233_14_gram20_left := by decide +kernel

private def box13233_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram18_right 0 0 8 10 (-57276840536684) true).map Grid.toRows)
private def box13233_14_gram20_right : Option (Grid 12) := box13233_14_gram20_rightRows.map Grid.ofRows
private theorem box13233_14_gram20_right_eq : splitChild? row13233Orientation.signs box13233_14_gram18_right 0 0 8 10 (-57276840536684) true = box13233_14_gram20_right := by decide +kernel

private def box13233_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram20_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_14_gram21_run0 : Option (Grid 12) := box13233_14_gram21_run0Rows.map Grid.ofRows
private theorem box13233_14_gram21_run0_eq : (box13233_14_gram20_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_14_gram21_run0 := by decide +kernel

private theorem box13233_14_gram21_run : box13233_14_gram20_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_14_gram21_run0 :=
  box13233_14_gram21_run0_eq

def box13233_14_gram21 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_14_gram21_checked : box13233_14_gram21.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram21_run (by decide +kernel)

private def box13233_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram20_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4))).map Grid.toRows)
private def box13233_14_gram22_run0 : Option (Grid 12) := box13233_14_gram22_run0Rows.map Grid.ofRows
private theorem box13233_14_gram22_run0_eq : (box13233_14_gram20_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4)) = box13233_14_gram22_run0 := by decide +kernel

private theorem box13233_14_gram22_run : box13233_14_gram20_right.bind (run row13233Orientation.signs 3 0x84bab385b8a4) = box13233_14_gram22_run0 :=
  box13233_14_gram22_run0_eq

private def box13233_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram22_run0 0 0 4 8 (133670502860001) false).map Grid.toRows)
private def box13233_14_gram22_left : Option (Grid 12) := box13233_14_gram22_leftRows.map Grid.ofRows
private theorem box13233_14_gram22_left_eq : splitChild? row13233Orientation.signs box13233_14_gram22_run0 0 0 4 8 (133670502860001) false = box13233_14_gram22_left := by decide +kernel

private def box13233_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram22_run0 0 0 4 8 (133670502860001) true).map Grid.toRows)
private def box13233_14_gram22_right : Option (Grid 12) := box13233_14_gram22_rightRows.map Grid.ofRows
private theorem box13233_14_gram22_right_eq : splitChild? row13233Orientation.signs box13233_14_gram22_run0 0 0 4 8 (133670502860001) true = box13233_14_gram22_right := by decide +kernel

private theorem box13233_14_gram23_run : box13233_14_gram22_left.bind (run row13233Orientation.signs 0 0x0) = box13233_14_gram22_left :=
  run_from_zero row13233Orientation.signs 0 box13233_14_gram22_left

private def box13233_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram22_left 0 0 8 10 (-43027601397697) false).map Grid.toRows)
private def box13233_14_gram23_left : Option (Grid 12) := box13233_14_gram23_leftRows.map Grid.ofRows
private theorem box13233_14_gram23_left_eq : splitChild? row13233Orientation.signs box13233_14_gram22_left 0 0 8 10 (-43027601397697) false = box13233_14_gram23_left := by decide +kernel

private def box13233_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram22_left 0 0 8 10 (-43027601397697) true).map Grid.toRows)
private def box13233_14_gram23_right : Option (Grid 12) := box13233_14_gram23_rightRows.map Grid.ofRows
private theorem box13233_14_gram23_right_eq : splitChild? row13233Orientation.signs box13233_14_gram22_left 0 0 8 10 (-43027601397697) true = box13233_14_gram23_right := by decide +kernel

private def box13233_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram23_left.bind (run row13233Orientation.signs 4 0xa183a831a38781a4))).map Grid.toRows)
private def box13233_14_gram24_run0 : Option (Grid 12) := box13233_14_gram24_run0Rows.map Grid.ofRows
private theorem box13233_14_gram24_run0_eq : (box13233_14_gram23_left.bind (run row13233Orientation.signs 4 0xa183a831a38781a4)) = box13233_14_gram24_run0 := by decide +kernel

private theorem box13233_14_gram24_run : box13233_14_gram23_left.bind (run row13233Orientation.signs 4 0xa183a831a38781a4) = box13233_14_gram24_run0 :=
  box13233_14_gram24_run0_eq

def box13233_14_gram24 : Tree 12 := .close 4 0xa183a831a38781a4
private theorem box13233_14_gram24_checked : box13233_14_gram24.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram24_run (by decide +kernel)

private def box13233_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram23_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_14_gram25_run0 : Option (Grid 12) := box13233_14_gram25_run0Rows.map Grid.ofRows
private theorem box13233_14_gram25_run0_eq : (box13233_14_gram23_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_14_gram25_run0 := by decide +kernel

private theorem box13233_14_gram25_run : box13233_14_gram23_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_14_gram25_run0 :=
  box13233_14_gram25_run0_eq

private def box13233_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram25_run0 0 0 4 8 (122791268598613) false).map Grid.toRows)
private def box13233_14_gram25_left : Option (Grid 12) := box13233_14_gram25_leftRows.map Grid.ofRows
private theorem box13233_14_gram25_left_eq : splitChild? row13233Orientation.signs box13233_14_gram25_run0 0 0 4 8 (122791268598613) false = box13233_14_gram25_left := by decide +kernel

private def box13233_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_14_gram25_run0 0 0 4 8 (122791268598613) true).map Grid.toRows)
private def box13233_14_gram25_right : Option (Grid 12) := box13233_14_gram25_rightRows.map Grid.ofRows
private theorem box13233_14_gram25_right_eq : splitChild? row13233Orientation.signs box13233_14_gram25_run0 0 0 4 8 (122791268598613) true = box13233_14_gram25_right := by decide +kernel

private def box13233_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram25_left.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310321021a964a842a8a2969286b1949384918481a38143403182a0431086b9b6a8a29642969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a4a984))).map Grid.toRows)
private def box13233_14_gram26_run0 : Option (Grid 12) := box13233_14_gram26_run0Rows.map Grid.ofRows
private theorem box13233_14_gram26_run0_eq : (box13233_14_gram25_left.bind (run row13233Orientation.signs 32 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310321021a964a842a8a2969286b1949384918481a38143403182a0431086b9b6a8a29642969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a4a984)) = box13233_14_gram26_run0 := by decide +kernel

private def box13233_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram26_run0.bind (run row13233Orientation.signs 18 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310))).map Grid.toRows)
private def box13233_14_gram26_run32 : Option (Grid 12) := box13233_14_gram26_run32Rows.map Grid.ofRows
private theorem box13233_14_gram26_run32_eq : (box13233_14_gram26_run0.bind (run row13233Orientation.signs 18 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310)) = box13233_14_gram26_run32 := by decide +kernel

private theorem box13233_14_gram26_run : box13233_14_gram25_left.bind (run row13233Orientation.signs 50 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310321021a964a842a8a2969286b1949384918481a38143403182a0431086b9b6a8a29642969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a4a984) = box13233_14_gram26_run32 :=
  run_from_eq row13233Orientation.signs 32 18 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310321021a964a842a8a2969286b1949384918481a38143403182a0431086b9b6a8a29642969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a4a984 box13233_14_gram26_run0_eq (box13233_14_gram26_run32_eq)

def box13233_14_gram26 : Tree 12 := .close 50 0x42ba42a8a29682b592b3b253b352b3413240431042a6b296a29692a44231403121304310321021a964a842a8a2969286b1949384918481a38143403182a0431086b9b6a8a29642969286a086a0846084a041403186b964a9b3a843a892a6b9a4b8a4a984
private theorem box13233_14_gram26_checked : box13233_14_gram26.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box13233_14_gram26_run (by decide +kernel)

private def box13233_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram25_right.bind (run row13233Orientation.signs 32 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286a086728591a4b194a1949384918481a380a38143a03182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a9847584))).map Grid.toRows)
private def box13233_14_gram27_run0 : Option (Grid 12) := box13233_14_gram27_run0Rows.map Grid.ofRows
private theorem box13233_14_gram27_run0_eq : (box13233_14_gram25_right.bind (run row13233Orientation.signs 32 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286a086728591a4b194a1949384918481a380a38143a03182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a9847584)) = box13233_14_gram27_run0 := by decide +kernel

private def box13233_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram27_run0.bind (run row13233Orientation.signs 29 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286))).map Grid.toRows)
private def box13233_14_gram27_run32 : Option (Grid 12) := box13233_14_gram27_run32Rows.map Grid.ofRows
private theorem box13233_14_gram27_run32_eq : (box13233_14_gram27_run0.bind (run row13233Orientation.signs 29 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286)) = box13233_14_gram27_run32 := by decide +kernel

private theorem box13233_14_gram27_run : box13233_14_gram25_right.bind (run row13233Orientation.signs 61 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286a086728591a4b194a1949384918481a380a38143a03182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a9847584) = box13233_14_gram27_run32 :=
  run_from_eq row13233Orientation.signs 32 29 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286a086728591a4b194a1949384918481a380a38143a03182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a9847584 box13233_14_gram27_run0_eq (box13233_14_gram27_run32_eq)

def box13233_14_gram27 : Tree 12 := .close 61 0x829492b342b382a3b253b352b341a3214321213032102197b296a2964296728582a3718392a172a132a02130321021a9b6a864a8a29682969286a086728591a4b194a1949384918481a380a38143a03182a0431086b9b6a8a2969286a086a0846084a041403186b964a943a892a64385b9a4b8a481a4a9847584
private theorem box13233_14_gram27_checked : box13233_14_gram27.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box13233_14_gram27_run (by decide +kernel)

def box13233_14_gram25 : Tree 12 := .split 1 0xa387 4 8 (122791268598613) box13233_14_gram26 box13233_14_gram27
private theorem box13233_14_gram25_checked : box13233_14_gram25.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram25_run box13233_14_gram25_left_eq box13233_14_gram25_right_eq box13233_14_gram26_checked box13233_14_gram27_checked

def box13233_14_gram23 : Tree 12 := .split 0 0x0 8 10 (-43027601397697) box13233_14_gram24 box13233_14_gram25
private theorem box13233_14_gram23_checked : box13233_14_gram23.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box13233_14_gram23_run box13233_14_gram23_left_eq box13233_14_gram23_right_eq box13233_14_gram24_checked box13233_14_gram25_checked

private def box13233_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram22_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b3414031431054ba4385a5b4b1838143b3414031431054ba4385a5b44031431054ba4385a5b463949384403164a8b1a754874387b3854385b8a481a4b784a5847584))).map Grid.toRows)
private def box13233_14_gram28_run0 : Option (Grid 12) := box13233_14_gram28_run0Rows.map Grid.ofRows
private theorem box13233_14_gram28_run0_eq : (box13233_14_gram22_right.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b3414031431054ba4385a5b4b1838143b3414031431054ba4385a5b44031431054ba4385a5b463949384403164a8b1a754874387b3854385b8a481a4b784a5847584)) = box13233_14_gram28_run0 := by decide +kernel

private def box13233_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram28_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b341))).map Grid.toRows)
private def box13233_14_gram28_run32 : Option (Grid 12) := box13233_14_gram28_run32Rows.map Grid.ofRows
private theorem box13233_14_gram28_run32_eq : (box13233_14_gram28_run0.bind (run row13233Orientation.signs 32 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b341)) = box13233_14_gram28_run32 := by decide +kernel

private def box13233_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_14_gram28_run32.bind (run row13233Orientation.signs 4 0x3210219792a632a6))).map Grid.toRows)
private def box13233_14_gram28_run64 : Option (Grid 12) := box13233_14_gram28_run64Rows.map Grid.ofRows
private theorem box13233_14_gram28_run64_eq : (box13233_14_gram28_run32.bind (run row13233Orientation.signs 4 0x3210219792a632a6)) = box13233_14_gram28_run64 := by decide +kernel

private theorem box13233_14_gram28_run : box13233_14_gram22_right.bind (run row13233Orientation.signs 68 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b3414031431054ba4385a5b4b1838143b3414031431054ba4385a5b44031431054ba4385a5b463949384403164a8b1a754874387b3854385b8a481a4b784a5847584) = box13233_14_gram28_run64 :=
  run_from_eq row13233Orientation.signs 32 36 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b3414031431054ba4385a5b4b1838143b3414031431054ba4385a5b44031431054ba4385a5b463949384403164a8b1a754874387b3854385b8a481a4b784a5847584 box13233_14_gram28_run0_eq (run_from_eq row13233Orientation.signs 32 4 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b341 box13233_14_gram28_run32_eq (box13233_14_gram28_run64_eq))

def box13233_14_gram28 : Tree 12 := .close 68 0x3210219792a632a6a985a28592857285a5b495849184a854a35482547183954381434250431084ba54ba63b963b842a8a387b3a54385a5b4b8a4938453845084a854a3545043b3414031431054ba4385a5b4b1838143b3414031431054ba4385a5b44031431054ba4385a5b463949384403164a8b1a754874387b3854385b8a481a4b784a5847584
private theorem box13233_14_gram28_checked : box13233_14_gram28.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box13233_14_gram28_run (by decide +kernel)

def box13233_14_gram22 : Tree 12 := .split 3 0x84bab385b8a4 4 8 (133670502860001) box13233_14_gram23 box13233_14_gram28
private theorem box13233_14_gram22_checked : box13233_14_gram22.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram22_run box13233_14_gram22_left_eq box13233_14_gram22_right_eq box13233_14_gram23_checked box13233_14_gram28_checked

def box13233_14_gram20 : Tree 12 := .split 0 0x0 8 10 (-57276840536684) box13233_14_gram21 box13233_14_gram22
private theorem box13233_14_gram20_checked : box13233_14_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram20_run box13233_14_gram20_left_eq box13233_14_gram20_right_eq box13233_14_gram21_checked box13233_14_gram22_checked

def box13233_14_gram18 : Tree 12 := .split 1 0x5487 8 10 (-85775318814658) box13233_14_gram19 box13233_14_gram20
private theorem box13233_14_gram18_checked : box13233_14_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_14_gram18_run box13233_14_gram18_left_eq box13233_14_gram18_right_eq box13233_14_gram19_checked box13233_14_gram20_checked

def box13233_14_gram0 : Tree 12 := .split 4 0xa9b6917421303210 4 8 (111912034337225) box13233_14_gram1 box13233_14_gram18
private theorem box13233_14_gram0_checked : box13233_14_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_14_start = true :=
  Tree.checkToFrom_split_eq box13233_14_gram0_run box13233_14_gram0_left_eq box13233_14_gram0_right_eq box13233_14_gram1_checked box13233_14_gram18_checked

def box13233_14 : CoherenceTree 12 := .box box13233_14_gram0

theorem box13233_14_checked : box13233_14.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13233_14_gram0)
    box13233_14_start_eq box13233_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
