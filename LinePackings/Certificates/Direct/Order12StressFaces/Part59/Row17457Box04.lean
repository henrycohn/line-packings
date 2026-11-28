module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17457_4_start : Option (Grid 12) := box17457_4_startRows.map Grid.ofRows
private theorem box17457_4_start_eq : (some (angleStart row17457Pattern row17457Cuts (205265626766245, 205635062673177))) = box17457_4_start := by decide +kernel

private theorem box17457_4_gram0_run : box17457_4_start.bind (run row17457Orientation.signs 0 0x0) = box17457_4_start :=
  run_from_zero row17457Orientation.signs 0 box17457_4_start

private def box17457_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_start 0 0 3 5 (-111770001300544) false).map Grid.toRows)
private def box17457_4_gram0_left : Option (Grid 12) := box17457_4_gram0_leftRows.map Grid.ofRows
private theorem box17457_4_gram0_left_eq : splitChild? row17457Orientation.signs box17457_4_start 0 0 3 5 (-111770001300544) false = box17457_4_gram0_left := by decide +kernel

private def box17457_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_start 0 0 3 5 (-111770001300544) true).map Grid.toRows)
private def box17457_4_gram0_right : Option (Grid 12) := box17457_4_gram0_rightRows.map Grid.ofRows
private theorem box17457_4_gram0_right_eq : splitChild? row17457Orientation.signs box17457_4_start 0 0 3 5 (-111770001300544) true = box17457_4_gram0_right := by decide +kernel

private def box17457_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram0_left.bind (run row17457Orientation.signs 20 0x63949143504380323241403121304320324140312130432032414031213032a54375a35442537352))).map Grid.toRows)
private def box17457_4_gram1_run0 : Option (Grid 12) := box17457_4_gram1_run0Rows.map Grid.ofRows
private theorem box17457_4_gram1_run0_eq : (box17457_4_gram0_left.bind (run row17457Orientation.signs 20 0x63949143504380323241403121304320324140312130432032414031213032a54375a35442537352)) = box17457_4_gram1_run0 := by decide +kernel

private theorem box17457_4_gram1_run : box17457_4_gram0_left.bind (run row17457Orientation.signs 20 0x63949143504380323241403121304320324140312130432032414031213032a54375a35442537352) = box17457_4_gram1_run0 :=
  box17457_4_gram1_run0_eq

private def box17457_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram1_run0 0 0 0 5 (81548419736626) false).map Grid.toRows)
private def box17457_4_gram1_left : Option (Grid 12) := box17457_4_gram1_leftRows.map Grid.ofRows
private theorem box17457_4_gram1_left_eq : splitChild? row17457Orientation.signs box17457_4_gram1_run0 0 0 0 5 (81548419736626) false = box17457_4_gram1_left := by decide +kernel

private def box17457_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram1_run0 0 0 0 5 (81548419736626) true).map Grid.toRows)
private def box17457_4_gram1_right : Option (Grid 12) := box17457_4_gram1_rightRows.map Grid.ofRows
private theorem box17457_4_gram1_right_eq : splitChild? row17457Orientation.signs box17457_4_gram1_run0 0 0 0 5 (81548419736626) true = box17457_4_gram1_right := by decide +kernel

private def box17457_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram1_left.bind (run row17457Orientation.signs 14 0x867287b1765071505130869570659853536250626052659065209810))).map Grid.toRows)
private def box17457_4_gram2_run0 : Option (Grid 12) := box17457_4_gram2_run0Rows.map Grid.ofRows
private theorem box17457_4_gram2_run0_eq : (box17457_4_gram1_left.bind (run row17457Orientation.signs 14 0x867287b1765071505130869570659853536250626052659065209810)) = box17457_4_gram2_run0 := by decide +kernel

private theorem box17457_4_gram2_run : box17457_4_gram1_left.bind (run row17457Orientation.signs 14 0x867287b1765071505130869570659853536250626052659065209810) = box17457_4_gram2_run0 :=
  box17457_4_gram2_run0_eq

def box17457_4_gram2 : Tree 12 := .close 14 0x867287b1765071505130869570659853536250626052659065209810
private theorem box17457_4_gram2_checked : box17457_4_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram2_run (by decide +kernel)

private def box17457_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250))).map Grid.toRows)
private def box17457_4_gram3_run0 : Option (Grid 12) := box17457_4_gram3_run0Rows.map Grid.ofRows
private theorem box17457_4_gram3_run0_eq : (box17457_4_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250)) = box17457_4_gram3_run0 := by decide +kernel

private theorem box17457_4_gram3_run : box17457_4_gram1_right.bind (run row17457Orientation.signs 4 0x4052403143504250) = box17457_4_gram3_run0 :=
  box17457_4_gram3_run0_eq

def box17457_4_gram3 : Tree 12 := .close 4 0x4052403143504250
private theorem box17457_4_gram3_checked : box17457_4_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram3_run (by decide +kernel)

def box17457_4_gram1 : Tree 12 := .split 20 0x63949143504380323241403121304320324140312130432032414031213032a54375a35442537352 0 5 (81548419736626) box17457_4_gram2 box17457_4_gram3
private theorem box17457_4_gram1_checked : box17457_4_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_4_gram1_run box17457_4_gram1_left_eq box17457_4_gram1_right_eq box17457_4_gram2_checked box17457_4_gram3_checked

private theorem box17457_4_gram4_run : box17457_4_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_4_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_4_gram0_right

private def box17457_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram0_right 0 0 0 5 (113466649514114) false).map Grid.toRows)
private def box17457_4_gram4_left : Option (Grid 12) := box17457_4_gram4_leftRows.map Grid.ofRows
private theorem box17457_4_gram4_left_eq : splitChild? row17457Orientation.signs box17457_4_gram0_right 0 0 0 5 (113466649514114) false = box17457_4_gram4_left := by decide +kernel

private def box17457_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram0_right 0 0 0 5 (113466649514114) true).map Grid.toRows)
private def box17457_4_gram4_right : Option (Grid 12) := box17457_4_gram4_rightRows.map Grid.ofRows
private theorem box17457_4_gram4_right_eq : splitChild? row17457Orientation.signs box17457_4_gram0_right 0 0 0 5 (113466649514114) true = box17457_4_gram4_right := by decide +kernel

private def box17457_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram4_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_4_gram5_run0 : Option (Grid 12) := box17457_4_gram5_run0Rows.map Grid.ofRows
private theorem box17457_4_gram5_run0_eq : (box17457_4_gram4_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_4_gram5_run0 := by decide +kernel

private theorem box17457_4_gram5_run : box17457_4_gram4_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_4_gram5_run0 :=
  box17457_4_gram5_run0_eq

private def box17457_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram5_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box17457_4_gram5_left : Option (Grid 12) := box17457_4_gram5_leftRows.map Grid.ofRows
private theorem box17457_4_gram5_left_eq : splitChild? row17457Orientation.signs box17457_4_gram5_run0 0 0 3 5 (-64837470614227) false = box17457_4_gram5_left := by decide +kernel

private def box17457_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram5_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box17457_4_gram5_right : Option (Grid 12) := box17457_4_gram5_rightRows.map Grid.ofRows
private theorem box17457_4_gram5_right_eq : splitChild? row17457Orientation.signs box17457_4_gram5_run0 0 0 3 5 (-64837470614227) true = box17457_4_gram5_right := by decide +kernel

private theorem box17457_4_gram6_run : box17457_4_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_4_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_4_gram5_left

private def box17457_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram5_left 0 0 0 5 (67982312627294) false).map Grid.toRows)
private def box17457_4_gram6_left : Option (Grid 12) := box17457_4_gram6_leftRows.map Grid.ofRows
private theorem box17457_4_gram6_left_eq : splitChild? row17457Orientation.signs box17457_4_gram5_left 0 0 0 5 (67982312627294) false = box17457_4_gram6_left := by decide +kernel

private def box17457_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram5_left 0 0 0 5 (67982312627294) true).map Grid.toRows)
private def box17457_4_gram6_right : Option (Grid 12) := box17457_4_gram6_rightRows.map Grid.ofRows
private theorem box17457_4_gram6_right_eq : splitChild? row17457Orientation.signs box17457_4_gram5_left 0 0 0 5 (67982312627294) true = box17457_4_gram6_right := by decide +kernel

private def box17457_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram6_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_4_gram7_run0 : Option (Grid 12) := box17457_4_gram7_run0Rows.map Grid.ofRows
private theorem box17457_4_gram7_run0_eq : (box17457_4_gram6_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_4_gram7_run0 := by decide +kernel

private theorem box17457_4_gram7_run : box17457_4_gram6_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_4_gram7_run0 :=
  box17457_4_gram7_run0_eq

def box17457_4_gram7 : Tree 12 := .close 2 0x60526590
private theorem box17457_4_gram7_checked : box17457_4_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram7_run (by decide +kernel)

private def box17457_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram6_right.bind (run row17457Orientation.signs 1 0x6590))).map Grid.toRows)
private def box17457_4_gram8_run0 : Option (Grid 12) := box17457_4_gram8_run0Rows.map Grid.ofRows
private theorem box17457_4_gram8_run0_eq : (box17457_4_gram6_right.bind (run row17457Orientation.signs 1 0x6590)) = box17457_4_gram8_run0 := by decide +kernel

private theorem box17457_4_gram8_run : box17457_4_gram6_right.bind (run row17457Orientation.signs 1 0x6590) = box17457_4_gram8_run0 :=
  box17457_4_gram8_run0_eq

private def box17457_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram8_run0 0 0 3 5 (-88303735957386) false).map Grid.toRows)
private def box17457_4_gram8_left : Option (Grid 12) := box17457_4_gram8_leftRows.map Grid.ofRows
private theorem box17457_4_gram8_left_eq : splitChild? row17457Orientation.signs box17457_4_gram8_run0 0 0 3 5 (-88303735957386) false = box17457_4_gram8_left := by decide +kernel

private def box17457_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram8_run0 0 0 3 5 (-88303735957386) true).map Grid.toRows)
private def box17457_4_gram8_right : Option (Grid 12) := box17457_4_gram8_rightRows.map Grid.ofRows
private theorem box17457_4_gram8_right_eq : splitChild? row17457Orientation.signs box17457_4_gram8_run0 0 0 3 5 (-88303735957386) true = box17457_4_gram8_right := by decide +kernel

private def box17457_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram8_left.bind (run row17457Orientation.signs 17 0xb2879143403121304310403132804310403143108695b985985342534053b5434031))).map Grid.toRows)
private def box17457_4_gram9_run0 : Option (Grid 12) := box17457_4_gram9_run0Rows.map Grid.ofRows
private theorem box17457_4_gram9_run0_eq : (box17457_4_gram8_left.bind (run row17457Orientation.signs 17 0xb2879143403121304310403132804310403143108695b985985342534053b5434031)) = box17457_4_gram9_run0 := by decide +kernel

private theorem box17457_4_gram9_run : box17457_4_gram8_left.bind (run row17457Orientation.signs 17 0xb2879143403121304310403132804310403143108695b985985342534053b5434031) = box17457_4_gram9_run0 :=
  box17457_4_gram9_run0_eq

private def box17457_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram9_run0 0 0 0 5 (90724481070704) false).map Grid.toRows)
private def box17457_4_gram9_left : Option (Grid 12) := box17457_4_gram9_leftRows.map Grid.ofRows
private theorem box17457_4_gram9_left_eq : splitChild? row17457Orientation.signs box17457_4_gram9_run0 0 0 0 5 (90724481070704) false = box17457_4_gram9_left := by decide +kernel

private def box17457_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram9_run0 0 0 0 5 (90724481070704) true).map Grid.toRows)
private def box17457_4_gram9_right : Option (Grid 12) := box17457_4_gram9_rightRows.map Grid.ofRows
private theorem box17457_4_gram9_right_eq : splitChild? row17457Orientation.signs box17457_4_gram9_run0 0 0 0 5 (90724481070704) true = box17457_4_gram9_right := by decide +kernel

private def box17457_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765070656052659051306520))).map Grid.toRows)
private def box17457_4_gram10_run0 : Option (Grid 12) := box17457_4_gram10_run0Rows.map Grid.ofRows
private theorem box17457_4_gram10_run0_eq : (box17457_4_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765070656052659051306520)) = box17457_4_gram10_run0 := by decide +kernel

private theorem box17457_4_gram10_run : box17457_4_gram9_left.bind (run row17457Orientation.signs 11 0x867287b1715086957062765070656052659051306520) = box17457_4_gram10_run0 :=
  box17457_4_gram10_run0_eq

def box17457_4_gram10 : Tree 12 := .close 11 0x867287b1715086957062765070656052659051306520
private theorem box17457_4_gram10_checked : box17457_4_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram10_run (by decide +kernel)

private def box17457_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram9_right.bind (run row17457Orientation.signs 32 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981b2819281ba51a0414031b3216490918042502150324021404310b287829551b4a154b05480534053914387b2b581b28192814031765043504250215051307120))).map Grid.toRows)
private def box17457_4_gram11_run0 : Option (Grid 12) := box17457_4_gram11_run0Rows.map Grid.ofRows
private theorem box17457_4_gram11_run0_eq : (box17457_4_gram9_right.bind (run row17457Orientation.signs 32 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981b2819281ba51a0414031b3216490918042502150324021404310b287829551b4a154b05480534053914387b2b581b28192814031765043504250215051307120)) = box17457_4_gram11_run0 := by decide +kernel

private def box17457_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram11_run0.bind (run row17457Orientation.signs 26 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981))).map Grid.toRows)
private def box17457_4_gram11_run32 : Option (Grid 12) := box17457_4_gram11_run32Rows.map Grid.ofRows
private theorem box17457_4_gram11_run32_eq : (box17457_4_gram11_run0.bind (run row17457Orientation.signs 26 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981)) = box17457_4_gram11_run32 := by decide +kernel

private theorem box17457_4_gram11_run : box17457_4_gram9_right.bind (run row17457Orientation.signs 58 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981b2819281ba51a0414031b3216490918042502150324021404310b287829551b4a154b05480534053914387b2b581b28192814031765043504250215051307120) = box17457_4_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 26 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981b2819281ba51a0414031b3216490918042502150324021404310b287829551b4a154b05480534053914387b2b581b28192814031765043504250215051307120 box17457_4_gram11_run0_eq (box17457_4_gram11_run32_eq)

def box17457_4_gram11 : Tree 12 := .close 58 0x876287b186b086a0a8908690a9607150a94070b9a0b7b09697a5a985a8b4b094b943904387b2b67286729762b64284328132b981b2819281ba51a0414031b3216490918042502150324021404310b287829551b4a154b05480534053914387b2b581b28192814031765043504250215051307120
private theorem box17457_4_gram11_checked : box17457_4_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram11_run (by decide +kernel)

def box17457_4_gram9 : Tree 12 := .split 17 0xb2879143403121304310403132804310403143108695b985985342534053b5434031 0 5 (90724481070704) box17457_4_gram10 box17457_4_gram11
private theorem box17457_4_gram9_checked : box17457_4_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box17457_4_gram9_run box17457_4_gram9_left_eq box17457_4_gram9_right_eq box17457_4_gram10_checked box17457_4_gram11_checked

private def box17457_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram8_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_4_gram12_run0 : Option (Grid 12) := box17457_4_gram12_run0Rows.map Grid.ofRows
private theorem box17457_4_gram12_run0_eq : (box17457_4_gram8_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_4_gram12_run0 := by decide +kernel

private theorem box17457_4_gram12_run : box17457_4_gram8_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_4_gram12_run0 :=
  box17457_4_gram12_run0_eq

private def box17457_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram12_run0 0 0 0 5 (90724481070704) false).map Grid.toRows)
private def box17457_4_gram12_left : Option (Grid 12) := box17457_4_gram12_leftRows.map Grid.ofRows
private theorem box17457_4_gram12_left_eq : splitChild? row17457Orientation.signs box17457_4_gram12_run0 0 0 0 5 (90724481070704) false = box17457_4_gram12_left := by decide +kernel

private def box17457_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram12_run0 0 0 0 5 (90724481070704) true).map Grid.toRows)
private def box17457_4_gram12_right : Option (Grid 12) := box17457_4_gram12_rightRows.map Grid.ofRows
private theorem box17457_4_gram12_right_eq : splitChild? row17457Orientation.signs box17457_4_gram12_run0 0 0 0 5 (90724481070704) true = box17457_4_gram12_right := by decide +kernel

private def box17457_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram12_left.bind (run row17457Orientation.signs 21 0x867287b18130712086958053706280326590765032502130652032108095706590536052659021505130))).map Grid.toRows)
private def box17457_4_gram13_run0 : Option (Grid 12) := box17457_4_gram13_run0Rows.map Grid.ofRows
private theorem box17457_4_gram13_run0_eq : (box17457_4_gram12_left.bind (run row17457Orientation.signs 21 0x867287b18130712086958053706280326590765032502130652032108095706590536052659021505130)) = box17457_4_gram13_run0 := by decide +kernel

private theorem box17457_4_gram13_run : box17457_4_gram12_left.bind (run row17457Orientation.signs 21 0x867287b18130712086958053706280326590765032502130652032108095706590536052659021505130) = box17457_4_gram13_run0 :=
  box17457_4_gram13_run0_eq

def box17457_4_gram13 : Tree 12 := .close 21 0x867287b18130712086958053706280326590765032502130652032108095706590536052659021505130
private theorem box17457_4_gram13_checked : box17457_4_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram13_run (by decide +kernel)

private def box17457_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram12_right.bind (run row17457Orientation.signs 14 0x40314350914340314350403143104031431040534031765043506520))).map Grid.toRows)
private def box17457_4_gram14_run0 : Option (Grid 12) := box17457_4_gram14_run0Rows.map Grid.ofRows
private theorem box17457_4_gram14_run0_eq : (box17457_4_gram12_right.bind (run row17457Orientation.signs 14 0x40314350914340314350403143104031431040534031765043506520)) = box17457_4_gram14_run0 := by decide +kernel

private theorem box17457_4_gram14_run : box17457_4_gram12_right.bind (run row17457Orientation.signs 14 0x40314350914340314350403143104031431040534031765043506520) = box17457_4_gram14_run0 :=
  box17457_4_gram14_run0_eq

private def box17457_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram14_run0 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box17457_4_gram14_left : Option (Grid 12) := box17457_4_gram14_leftRows.map Grid.ofRows
private theorem box17457_4_gram14_left_eq : splitChild? row17457Orientation.signs box17457_4_gram14_run0 0 0 3 5 (-76570603285807) false = box17457_4_gram14_left := by decide +kernel

private def box17457_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram14_run0 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box17457_4_gram14_right : Option (Grid 12) := box17457_4_gram14_rightRows.map Grid.ofRows
private theorem box17457_4_gram14_right_eq : splitChild? row17457Orientation.signs box17457_4_gram14_run0 0 0 3 5 (-76570603285807) true = box17457_4_gram14_right := by decide +kernel

private def box17457_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281403191804250324043108295819392539143809192814031849091804250324043108695b9859853425380534053b54391438091324140314350425021505130))).map Grid.toRows)
private def box17457_4_gram15_run0 : Option (Grid 12) := box17457_4_gram15_run0Rows.map Grid.ofRows
private theorem box17457_4_gram15_run0_eq : (box17457_4_gram14_left.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281403191804250324043108295819392539143809192814031849091804250324043108695b9859853425380534053b54391438091324140314350425021505130)) = box17457_4_gram15_run0 := by decide +kernel

private def box17457_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281))).map Grid.toRows)
private def box17457_4_gram15_run32 : Option (Grid 12) := box17457_4_gram15_run32Rows.map Grid.ofRows
private theorem box17457_4_gram15_run32_eq : (box17457_4_gram15_run0.bind (run row17457Orientation.signs 32 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281)) = box17457_4_gram15_run32 := by decide +kernel

private def box17457_4_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram15_run32.bind (run row17457Orientation.signs 16 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062))).map Grid.toRows)
private def box17457_4_gram15_run64 : Option (Grid 12) := box17457_4_gram15_run64Rows.map Grid.ofRows
private theorem box17457_4_gram15_run64_eq : (box17457_4_gram15_run32.bind (run row17457Orientation.signs 16 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062)) = box17457_4_gram15_run64 := by decide +kernel

private theorem box17457_4_gram15_run : box17457_4_gram14_left.bind (run row17457Orientation.signs 80 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281403191804250324043108295819392539143809192814031849091804250324043108695b9859853425380534053b54391438091324140314350425021505130) = box17457_4_gram15_run64 :=
  run_from_eq row17457Orientation.signs 32 48 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281403191804250324043108295819392539143809192814031849091804250324043108695b9859853425380534053b54391438091324140314350425021505130 box17457_4_gram15_run0_eq (run_from_eq row17457Orientation.signs 32 16 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281 box17457_4_gram15_run32_eq (box17457_4_gram15_run64_eq))

def box17457_4_gram15 : Tree 12 := .close 80 0xa096a9b4b9a4a094ba91b9814031a96043109485a97581938453a1829762a062a041403191804310a2968295a985a875a8b4845392539143a1828762ba428091b281403132404310a2968295a985a875a8b481938453925391438762ba42b281403191804250324043108295819392539143809192814031849091804250324043108695b9859853425380534053b54391438091324140314350425021505130
private theorem box17457_4_gram15_checked : box17457_4_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram15_run (by decide +kernel)

private def box17457_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram14_right.bind (run row17457Orientation.signs 20 0x82b78762b28186907650813021308295928392538053659032503210869580959853905321505130))).map Grid.toRows)
private def box17457_4_gram16_run0 : Option (Grid 12) := box17457_4_gram16_run0Rows.map Grid.ofRows
private theorem box17457_4_gram16_run0_eq : (box17457_4_gram14_right.bind (run row17457Orientation.signs 20 0x82b78762b28186907650813021308295928392538053659032503210869580959853905321505130)) = box17457_4_gram16_run0 := by decide +kernel

private theorem box17457_4_gram16_run : box17457_4_gram14_right.bind (run row17457Orientation.signs 20 0x82b78762b28186907650813021308295928392538053659032503210869580959853905321505130) = box17457_4_gram16_run0 :=
  box17457_4_gram16_run0_eq

def box17457_4_gram16 : Tree 12 := .close 20 0x82b78762b28186907650813021308295928392538053659032503210869580959853905321505130
private theorem box17457_4_gram16_checked : box17457_4_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram16_run (by decide +kernel)

def box17457_4_gram14 : Tree 12 := .split 14 0x40314350914340314350403143104031431040534031765043506520 3 5 (-76570603285807) box17457_4_gram15 box17457_4_gram16
private theorem box17457_4_gram14_checked : box17457_4_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram14_run box17457_4_gram14_left_eq box17457_4_gram14_right_eq box17457_4_gram15_checked box17457_4_gram16_checked

def box17457_4_gram12 : Tree 12 := .split 1 0x9853 0 5 (90724481070704) box17457_4_gram13 box17457_4_gram14
private theorem box17457_4_gram12_checked : box17457_4_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram12_run box17457_4_gram12_left_eq box17457_4_gram12_right_eq box17457_4_gram13_checked box17457_4_gram14_checked

def box17457_4_gram8 : Tree 12 := .split 1 0x6590 3 5 (-88303735957386) box17457_4_gram9 box17457_4_gram12
private theorem box17457_4_gram8_checked : box17457_4_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram8_run box17457_4_gram8_left_eq box17457_4_gram8_right_eq box17457_4_gram9_checked box17457_4_gram12_checked

def box17457_4_gram6 : Tree 12 := .split 0 0x0 0 5 (67982312627294) box17457_4_gram7 box17457_4_gram8
private theorem box17457_4_gram6_checked : box17457_4_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_4_gram6_run box17457_4_gram6_left_eq box17457_4_gram6_right_eq box17457_4_gram7_checked box17457_4_gram8_checked

private def box17457_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram5_right.bind (run row17457Orientation.signs 9 0x539898535398985353989853328053989853))).map Grid.toRows)
private def box17457_4_gram17_run0 : Option (Grid 12) := box17457_4_gram17_run0Rows.map Grid.ofRows
private theorem box17457_4_gram17_run0_eq : (box17457_4_gram5_right.bind (run row17457Orientation.signs 9 0x539898535398985353989853328053989853)) = box17457_4_gram17_run0 := by decide +kernel

private theorem box17457_4_gram17_run : box17457_4_gram5_right.bind (run row17457Orientation.signs 9 0x539898535398985353989853328053989853) = box17457_4_gram17_run0 :=
  box17457_4_gram17_run0_eq

private def box17457_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram17_run0 0 0 0 5 (67982312627294) false).map Grid.toRows)
private def box17457_4_gram17_left : Option (Grid 12) := box17457_4_gram17_leftRows.map Grid.ofRows
private theorem box17457_4_gram17_left_eq : splitChild? row17457Orientation.signs box17457_4_gram17_run0 0 0 0 5 (67982312627294) false = box17457_4_gram17_left := by decide +kernel

private def box17457_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram17_run0 0 0 0 5 (67982312627294) true).map Grid.toRows)
private def box17457_4_gram17_right : Option (Grid 12) := box17457_4_gram17_rightRows.map Grid.ofRows
private theorem box17457_4_gram17_right_eq : splitChild? row17457Orientation.signs box17457_4_gram17_run0 0 0 0 5 (67982312627294) true = box17457_4_gram17_right := by decide +kernel

private def box17457_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram17_left.bind (run row17457Orientation.signs 2 0x60526590))).map Grid.toRows)
private def box17457_4_gram18_run0 : Option (Grid 12) := box17457_4_gram18_run0Rows.map Grid.ofRows
private theorem box17457_4_gram18_run0_eq : (box17457_4_gram17_left.bind (run row17457Orientation.signs 2 0x60526590)) = box17457_4_gram18_run0 := by decide +kernel

private theorem box17457_4_gram18_run : box17457_4_gram17_left.bind (run row17457Orientation.signs 2 0x60526590) = box17457_4_gram18_run0 :=
  box17457_4_gram18_run0_eq

def box17457_4_gram18 : Tree 12 := .close 2 0x60526590
private theorem box17457_4_gram18_checked : box17457_4_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram18_run (by decide +kernel)

private def box17457_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram17_right.bind (run row17457Orientation.signs 31 0x82b78762b28182b78762b2818690213032108295925376502130321053988095926598538053605265902130321053988695985390532150513021306520))).map Grid.toRows)
private def box17457_4_gram19_run0 : Option (Grid 12) := box17457_4_gram19_run0Rows.map Grid.ofRows
private theorem box17457_4_gram19_run0_eq : (box17457_4_gram17_right.bind (run row17457Orientation.signs 31 0x82b78762b28182b78762b2818690213032108295925376502130321053988095926598538053605265902130321053988695985390532150513021306520)) = box17457_4_gram19_run0 := by decide +kernel

private theorem box17457_4_gram19_run : box17457_4_gram17_right.bind (run row17457Orientation.signs 31 0x82b78762b28182b78762b2818690213032108295925376502130321053988095926598538053605265902130321053988695985390532150513021306520) = box17457_4_gram19_run0 :=
  box17457_4_gram19_run0_eq

def box17457_4_gram19 : Tree 12 := .close 31 0x82b78762b28182b78762b2818690213032108295925376502130321053988095926598538053605265902130321053988695985390532150513021306520
private theorem box17457_4_gram19_checked : box17457_4_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram19_run (by decide +kernel)

def box17457_4_gram17 : Tree 12 := .split 9 0x539898535398985353989853328053989853 0 5 (67982312627294) box17457_4_gram18 box17457_4_gram19
private theorem box17457_4_gram17_checked : box17457_4_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram17_run box17457_4_gram17_left_eq box17457_4_gram17_right_eq box17457_4_gram18_checked box17457_4_gram19_checked

def box17457_4_gram5 : Tree 12 := .split 1 0x7052 3 5 (-64837470614227) box17457_4_gram6 box17457_4_gram17
private theorem box17457_4_gram5_checked : box17457_4_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_4_gram5_run box17457_4_gram5_left_eq box17457_4_gram5_right_eq box17457_4_gram6_checked box17457_4_gram17_checked

private def box17457_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram4_right.bind (run row17457Orientation.signs 6 0x40314310403176a540956590))).map Grid.toRows)
private def box17457_4_gram20_run0 : Option (Grid 12) := box17457_4_gram20_run0Rows.map Grid.ofRows
private theorem box17457_4_gram20_run0_eq : (box17457_4_gram4_right.bind (run row17457Orientation.signs 6 0x40314310403176a540956590)) = box17457_4_gram20_run0 := by decide +kernel

private theorem box17457_4_gram20_run : box17457_4_gram4_right.bind (run row17457Orientation.signs 6 0x40314310403176a540956590) = box17457_4_gram20_run0 :=
  box17457_4_gram20_run0_eq

private def box17457_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram20_run0 0 0 3 5 (-64837470614227) false).map Grid.toRows)
private def box17457_4_gram20_left : Option (Grid 12) := box17457_4_gram20_leftRows.map Grid.ofRows
private theorem box17457_4_gram20_left_eq : splitChild? row17457Orientation.signs box17457_4_gram20_run0 0 0 3 5 (-64837470614227) false = box17457_4_gram20_left := by decide +kernel

private def box17457_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram20_run0 0 0 3 5 (-64837470614227) true).map Grid.toRows)
private def box17457_4_gram20_right : Option (Grid 12) := box17457_4_gram20_rightRows.map Grid.ofRows
private theorem box17457_4_gram20_right_eq : splitChild? row17457Orientation.signs box17457_4_gram20_run0 0 0 3 5 (-64837470614227) true = box17457_4_gram20_right := by decide +kernel

private def box17457_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram20_left.bind (run row17457Orientation.signs 32 0x813240314250215032405140214051304310b28791439043504387b2b28140314250215091405140513043109043504340314310b287403143104253405340314310))).map Grid.toRows)
private def box17457_4_gram21_run0 : Option (Grid 12) := box17457_4_gram21_run0Rows.map Grid.ofRows
private theorem box17457_4_gram21_run0_eq : (box17457_4_gram20_left.bind (run row17457Orientation.signs 32 0x813240314250215032405140214051304310b28791439043504387b2b28140314250215091405140513043109043504340314310b287403143104253405340314310)) = box17457_4_gram21_run0 := by decide +kernel

private def box17457_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram21_run0.bind (run row17457Orientation.signs 1 0x8132))).map Grid.toRows)
private def box17457_4_gram21_run32 : Option (Grid 12) := box17457_4_gram21_run32Rows.map Grid.ofRows
private theorem box17457_4_gram21_run32_eq : (box17457_4_gram21_run0.bind (run row17457Orientation.signs 1 0x8132)) = box17457_4_gram21_run32 := by decide +kernel

private theorem box17457_4_gram21_run : box17457_4_gram20_left.bind (run row17457Orientation.signs 33 0x813240314250215032405140214051304310b28791439043504387b2b28140314250215091405140513043109043504340314310b287403143104253405340314310) = box17457_4_gram21_run32 :=
  run_from_eq row17457Orientation.signs 32 1 0x813240314250215032405140214051304310b28791439043504387b2b28140314250215091405140513043109043504340314310b287403143104253405340314310 box17457_4_gram21_run0_eq (box17457_4_gram21_run32_eq)

private def box17457_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram21_run32 0 0 0 5 (130376879339132) false).map Grid.toRows)
private def box17457_4_gram21_left : Option (Grid 12) := box17457_4_gram21_leftRows.map Grid.ofRows
private theorem box17457_4_gram21_left_eq : splitChild? row17457Orientation.signs box17457_4_gram21_run32 0 0 0 5 (130376879339132) false = box17457_4_gram21_left := by decide +kernel

private def box17457_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_4_gram21_run32 0 0 0 5 (130376879339132) true).map Grid.toRows)
private def box17457_4_gram21_right : Option (Grid 12) := box17457_4_gram21_rightRows.map Grid.ofRows
private theorem box17457_4_gram21_right_eq : splitChild? row17457Orientation.signs box17457_4_gram21_run32 0 0 0 5 (130376879339132) true = box17457_4_gram21_right := by decide +kernel

private def box17457_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram21_left.bind (run row17457Orientation.signs 32 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091b981b2818690659064909180765042505310b2878695b054b983985380539143904387b2705281328091b2814031b32165902150324051402140513053104310))).map Grid.toRows)
private def box17457_4_gram22_run0 : Option (Grid 12) := box17457_4_gram22_run0Rows.map Grid.ofRows
private theorem box17457_4_gram22_run0_eq : (box17457_4_gram21_left.bind (run row17457Orientation.signs 32 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091b981b2818690659064909180765042505310b2878695b054b983985380539143904387b2705281328091b2814031b32165902150324051402140513053104310)) = box17457_4_gram22_run0 := by decide +kernel

private def box17457_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram22_run0.bind (run row17457Orientation.signs 18 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091))).map Grid.toRows)
private def box17457_4_gram22_run32 : Option (Grid 12) := box17457_4_gram22_run32Rows.map Grid.ofRows
private theorem box17457_4_gram22_run32_eq : (box17457_4_gram22_run0.bind (run row17457Orientation.signs 18 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091)) = box17457_4_gram22_run32 := by decide +kernel

private theorem box17457_4_gram22_run : box17457_4_gram21_left.bind (run row17457Orientation.signs 50 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091b981b2818690659064909180765042505310b2878695b054b983985380539143904387b2705281328091b2814031b32165902150324051402140513053104310) = box17457_4_gram22_run32 :=
  run_from_eq row17457Orientation.signs 32 18 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091b981b2818690659064909180765042505310b2878695b054b983985380539143904387b2705281328091b2814031b32165902150324051402140513053104310 box17457_4_gram22_run0_eq (box17457_4_gram22_run32_eq)

def box17457_4_gram22 : Tree 12 := .close 50 0xb672b28176b0b69081902180b95080b6b0868695b09498538053b543b672b642b0918091b981b2818690659064909180765042505310b2878695b054b983985380539143904387b2705281328091b2814031b32165902150324051402140513053104310
private theorem box17457_4_gram22_checked : box17457_4_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box17457_4_gram22_run (by decide +kernel)

private def box17457_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram21_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_4_gram23_run0 : Option (Grid 12) := box17457_4_gram23_run0Rows.map Grid.ofRows
private theorem box17457_4_gram23_run0_eq : (box17457_4_gram21_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_4_gram23_run0 := by decide +kernel

private theorem box17457_4_gram23_run : box17457_4_gram21_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_4_gram23_run0 :=
  box17457_4_gram23_run0_eq

def box17457_4_gram23 : Tree 12 := .close 1 0x4350
private theorem box17457_4_gram23_checked : box17457_4_gram23.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram23_run (by decide +kernel)

def box17457_4_gram21 : Tree 12 := .split 33 0x813240314250215032405140214051304310b28791439043504387b2b28140314250215091405140513043109043504340314310b287403143104253405340314310 0 5 (130376879339132) box17457_4_gram22 box17457_4_gram23
private theorem box17457_4_gram21_checked : box17457_4_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box17457_4_gram21_run box17457_4_gram21_left_eq box17457_4_gram21_right_eq box17457_4_gram22_checked box17457_4_gram23_checked

private def box17457_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram20_right.bind (run row17457Orientation.signs 32 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091324140318490918021804250431053985098b985985380534053b543914380914031918021304310539898538053405340314310539886959853914340314310))).map Grid.toRows)
private def box17457_4_gram24_run0 : Option (Grid 12) := box17457_4_gram24_run0Rows.map Grid.ofRows
private theorem box17457_4_gram24_run0_eq : (box17457_4_gram20_right.bind (run row17457Orientation.signs 32 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091324140318490918021804250431053985098b985985380534053b543914380914031918021304310539898538053405340314310539886959853914340314310)) = box17457_4_gram24_run0 := by decide +kernel

private def box17457_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram24_run0.bind (run row17457Orientation.signs 32 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091))).map Grid.toRows)
private def box17457_4_gram24_run32 : Option (Grid 12) := box17457_4_gram24_run32Rows.map Grid.ofRows
private theorem box17457_4_gram24_run32_eq : (box17457_4_gram24_run0.bind (run row17457Orientation.signs 32 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091)) = box17457_4_gram24_run32 := by decide +kernel

private def box17457_4_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_4_gram24_run32.bind (run row17457Orientation.signs 27 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b09481939853))).map Grid.toRows)
private def box17457_4_gram24_run64 : Option (Grid 12) := box17457_4_gram24_run64Rows.map Grid.ofRows
private theorem box17457_4_gram24_run64_eq : (box17457_4_gram24_run32.bind (run row17457Orientation.signs 27 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b09481939853)) = box17457_4_gram24_run64 := by decide +kernel

private theorem box17457_4_gram24_run : box17457_4_gram20_right.bind (run row17457Orientation.signs 91 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091324140318490918021804250431053985098b985985380534053b543914380914031918021304310539898538053405340314310539886959853914340314310) = box17457_4_gram24_run64 :=
  run_from_eq row17457Orientation.signs 32 59 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091324140318490918021804250431053985098b985985380534053b543914380914031918021304310539898538053405340314310539886959853914340314310 box17457_4_gram24_run0_eq (run_from_eq row17457Orientation.signs 32 27 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091 box17457_4_gram24_run32_eq (box17457_4_gram24_run64_eq))

def box17457_4_gram24 : Tree 12 := .close 91 0x109890b680b6b096b0949853405391439043b672b981b281403186b0b6908690b6809180218043105398b28782959485b0948193985384539253805340539143904387b2b672b6428091b981b2819281b08140318690649091802180324043105398b287948581939853845342538053405391438091324140318490918021804250431053985098b985985380534053b543914380914031918021304310539898538053405340314310539886959853914340314310
private theorem box17457_4_gram24_checked : box17457_4_gram24.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_4_gram24_run (by decide +kernel)

def box17457_4_gram20 : Tree 12 := .split 6 0x40314310403176a540956590 3 5 (-64837470614227) box17457_4_gram21 box17457_4_gram24
private theorem box17457_4_gram20_checked : box17457_4_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram20_run box17457_4_gram20_left_eq box17457_4_gram20_right_eq box17457_4_gram21_checked box17457_4_gram24_checked

def box17457_4_gram4 : Tree 12 := .split 0 0x0 0 5 (113466649514114) box17457_4_gram5 box17457_4_gram20
private theorem box17457_4_gram4_checked : box17457_4_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_4_gram4_run box17457_4_gram4_left_eq box17457_4_gram4_right_eq box17457_4_gram5_checked box17457_4_gram20_checked

def box17457_4_gram0 : Tree 12 := .split 0 0x0 3 5 (-111770001300544) box17457_4_gram1 box17457_4_gram4
private theorem box17457_4_gram0_checked : box17457_4_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_4_start = true :=
  Tree.checkToFrom_split_eq box17457_4_gram0_run box17457_4_gram0_left_eq box17457_4_gram0_right_eq box17457_4_gram1_checked box17457_4_gram4_checked

def box17457_4 : CoherenceTree 12 := .box box17457_4_gram0

theorem box17457_4_checked : box17457_4.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17457_4_gram0)
    box17457_4_start_eq box17457_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
