module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17457_0_start : Option (Grid 12) := box17457_0_startRows.map Grid.ofRows
private theorem box17457_0_start_eq : (some (angleStart row17457Pattern row17457Cuts (203787883138514, 204157319045446))) = box17457_0_start := by decide +kernel

private def box17457_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_start.bind (run row17457Orientation.signs 4 0x403143912130a094))).map Grid.toRows)
private def box17457_0_gram0_run0 : Option (Grid 12) := box17457_0_gram0_run0Rows.map Grid.ofRows
private theorem box17457_0_gram0_run0_eq : (box17457_0_start.bind (run row17457Orientation.signs 4 0x403143912130a094)) = box17457_0_gram0_run0 := by decide +kernel

private theorem box17457_0_gram0_run : box17457_0_start.bind (run row17457Orientation.signs 4 0x403143912130a094) = box17457_0_gram0_run0 :=
  box17457_0_gram0_run0_eq

private def box17457_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram0_run0 0 0 3 5 (-108883598559678) false).map Grid.toRows)
private def box17457_0_gram0_left : Option (Grid 12) := box17457_0_gram0_leftRows.map Grid.ofRows
private theorem box17457_0_gram0_left_eq : splitChild? row17457Orientation.signs box17457_0_gram0_run0 0 0 3 5 (-108883598559678) false = box17457_0_gram0_left := by decide +kernel

private def box17457_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram0_run0 0 0 3 5 (-108883598559678) true).map Grid.toRows)
private def box17457_0_gram0_right : Option (Grid 12) := box17457_0_gram0_rightRows.map Grid.ofRows
private theorem box17457_0_gram0_right_eq : splitChild? row17457Orientation.signs box17457_0_gram0_run0 0 0 3 5 (-108883598559678) true = box17457_0_gram0_right := by decide +kernel

private theorem box17457_0_gram1_run : box17457_0_gram0_left.bind (run row17457Orientation.signs 0 0x0) = box17457_0_gram0_left :=
  run_from_zero row17457Orientation.signs 0 box17457_0_gram0_left

private def box17457_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram0_left 0 0 0 5 (84656324290586) false).map Grid.toRows)
private def box17457_0_gram1_left : Option (Grid 12) := box17457_0_gram1_leftRows.map Grid.ofRows
private theorem box17457_0_gram1_left_eq : splitChild? row17457Orientation.signs box17457_0_gram0_left 0 0 0 5 (84656324290586) false = box17457_0_gram1_left := by decide +kernel

private def box17457_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram0_left 0 0 0 5 (84656324290586) true).map Grid.toRows)
private def box17457_0_gram1_right : Option (Grid 12) := box17457_0_gram1_rightRows.map Grid.ofRows
private theorem box17457_0_gram1_right_eq : splitChild? row17457Orientation.signs box17457_0_gram0_left 0 0 0 5 (84656324290586) true = box17457_0_gram1_right := by decide +kernel

private def box17457_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram1_left.bind (run row17457Orientation.signs 6 0x507676a56052659076506520))).map Grid.toRows)
private def box17457_0_gram2_run0 : Option (Grid 12) := box17457_0_gram2_run0Rows.map Grid.ofRows
private theorem box17457_0_gram2_run0_eq : (box17457_0_gram1_left.bind (run row17457Orientation.signs 6 0x507676a56052659076506520)) = box17457_0_gram2_run0 := by decide +kernel

private theorem box17457_0_gram2_run : box17457_0_gram1_left.bind (run row17457Orientation.signs 6 0x507676a56052659076506520) = box17457_0_gram2_run0 :=
  box17457_0_gram2_run0_eq

def box17457_0_gram2 : Tree 12 := .close 6 0x507676a56052659076506520
private theorem box17457_0_gram2_checked : box17457_0_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram2_run (by decide +kernel)

private def box17457_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram1_right.bind (run row17457Orientation.signs 3 0x403143104053))).map Grid.toRows)
private def box17457_0_gram3_run0 : Option (Grid 12) := box17457_0_gram3_run0Rows.map Grid.ofRows
private theorem box17457_0_gram3_run0_eq : (box17457_0_gram1_right.bind (run row17457Orientation.signs 3 0x403143104053)) = box17457_0_gram3_run0 := by decide +kernel

private theorem box17457_0_gram3_run : box17457_0_gram1_right.bind (run row17457Orientation.signs 3 0x403143104053) = box17457_0_gram3_run0 :=
  box17457_0_gram3_run0_eq

def box17457_0_gram3 : Tree 12 := .close 3 0x403143104053
private theorem box17457_0_gram3_checked : box17457_0_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram3_run (by decide +kernel)

def box17457_0_gram1 : Tree 12 := .split 0 0x0 0 5 (84656324290586) box17457_0_gram2 box17457_0_gram3
private theorem box17457_0_gram1_checked : box17457_0_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17457_0_gram1_run box17457_0_gram1_left_eq box17457_0_gram1_right_eq box17457_0_gram2_checked box17457_0_gram3_checked

private def box17457_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram0_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_0_gram4_run0 : Option (Grid 12) := box17457_0_gram4_run0Rows.map Grid.ofRows
private theorem box17457_0_gram4_run0_eq : (box17457_0_gram0_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_0_gram4_run0 := by decide +kernel

private theorem box17457_0_gram4_run : box17457_0_gram0_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_0_gram4_run0 :=
  box17457_0_gram4_run0_eq

private def box17457_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram4_run0 0 0 0 5 (111320701832466) false).map Grid.toRows)
private def box17457_0_gram4_left : Option (Grid 12) := box17457_0_gram4_leftRows.map Grid.ofRows
private theorem box17457_0_gram4_left_eq : splitChild? row17457Orientation.signs box17457_0_gram4_run0 0 0 0 5 (111320701832466) false = box17457_0_gram4_left := by decide +kernel

private def box17457_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram4_run0 0 0 0 5 (111320701832466) true).map Grid.toRows)
private def box17457_0_gram4_right : Option (Grid 12) := box17457_0_gram4_rightRows.map Grid.ofRows
private theorem box17457_0_gram4_right_eq : splitChild? row17457Orientation.signs box17457_0_gram4_run0 0 0 0 5 (111320701832466) true = box17457_0_gram4_right := by decide +kernel

private def box17457_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram4_left.bind (run row17457Orientation.signs 6 0x765065205062705260526590))).map Grid.toRows)
private def box17457_0_gram5_run0 : Option (Grid 12) := box17457_0_gram5_run0Rows.map Grid.ofRows
private theorem box17457_0_gram5_run0_eq : (box17457_0_gram4_left.bind (run row17457Orientation.signs 6 0x765065205062705260526590)) = box17457_0_gram5_run0 := by decide +kernel

private theorem box17457_0_gram5_run : box17457_0_gram4_left.bind (run row17457Orientation.signs 6 0x765065205062705260526590) = box17457_0_gram5_run0 :=
  box17457_0_gram5_run0_eq

private def box17457_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram5_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box17457_0_gram5_left : Option (Grid 12) := box17457_0_gram5_leftRows.map Grid.ofRows
private theorem box17457_0_gram5_left_eq : splitChild? row17457Orientation.signs box17457_0_gram5_run0 0 0 3 5 (-61246738316794) false = box17457_0_gram5_left := by decide +kernel

private def box17457_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram5_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box17457_0_gram5_right : Option (Grid 12) := box17457_0_gram5_rightRows.map Grid.ofRows
private theorem box17457_0_gram5_right_eq : splitChild? row17457Orientation.signs box17457_0_gram5_run0 0 0 3 5 (-61246738316794) true = box17457_0_gram5_right := by decide +kernel

private theorem box17457_0_gram6_run : box17457_0_gram5_left.bind (run row17457Orientation.signs 0 0x0) = box17457_0_gram5_left :=
  run_from_zero row17457Orientation.signs 0 box17457_0_gram5_left

private def box17457_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram5_left 0 0 0 5 (77440947694246) false).map Grid.toRows)
private def box17457_0_gram6_left : Option (Grid 12) := box17457_0_gram6_leftRows.map Grid.ofRows
private theorem box17457_0_gram6_left_eq : splitChild? row17457Orientation.signs box17457_0_gram5_left 0 0 0 5 (77440947694246) false = box17457_0_gram6_left := by decide +kernel

private def box17457_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram5_left 0 0 0 5 (77440947694246) true).map Grid.toRows)
private def box17457_0_gram6_right : Option (Grid 12) := box17457_0_gram6_rightRows.map Grid.ofRows
private theorem box17457_0_gram6_right_eq : splitChild? row17457Orientation.signs box17457_0_gram5_left 0 0 0 5 (77440947694246) true = box17457_0_gram6_right := by decide +kernel

private def box17457_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram6_left.bind (run row17457Orientation.signs 6 0x60a5a0757062705260526590))).map Grid.toRows)
private def box17457_0_gram7_run0 : Option (Grid 12) := box17457_0_gram7_run0Rows.map Grid.ofRows
private theorem box17457_0_gram7_run0_eq : (box17457_0_gram6_left.bind (run row17457Orientation.signs 6 0x60a5a0757062705260526590)) = box17457_0_gram7_run0 := by decide +kernel

private theorem box17457_0_gram7_run : box17457_0_gram6_left.bind (run row17457Orientation.signs 6 0x60a5a0757062705260526590) = box17457_0_gram7_run0 :=
  box17457_0_gram7_run0_eq

def box17457_0_gram7 : Tree 12 := .close 6 0x60a5a0757062705260526590
private theorem box17457_0_gram7_checked : box17457_0_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram7_run (by decide +kernel)

private def box17457_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram6_right.bind (run row17457Orientation.signs 2 0x76503280))).map Grid.toRows)
private def box17457_0_gram8_run0 : Option (Grid 12) := box17457_0_gram8_run0Rows.map Grid.ofRows
private theorem box17457_0_gram8_run0_eq : (box17457_0_gram6_right.bind (run row17457Orientation.signs 2 0x76503280)) = box17457_0_gram8_run0 := by decide +kernel

private theorem box17457_0_gram8_run : box17457_0_gram6_right.bind (run row17457Orientation.signs 2 0x76503280) = box17457_0_gram8_run0 :=
  box17457_0_gram8_run0_eq

private def box17457_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram8_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box17457_0_gram8_left : Option (Grid 12) := box17457_0_gram8_leftRows.map Grid.ofRows
private theorem box17457_0_gram8_left_eq : splitChild? row17457Orientation.signs box17457_0_gram8_run0 0 0 3 5 (-85065168438236) false = box17457_0_gram8_left := by decide +kernel

private def box17457_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram8_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box17457_0_gram8_right : Option (Grid 12) := box17457_0_gram8_rightRows.map Grid.ofRows
private theorem box17457_0_gram8_right_eq : splitChild? row17457Orientation.signs box17457_0_gram8_run0 0 0 3 5 (-85065168438236) true = box17457_0_gram8_right := by decide +kernel

private def box17457_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram8_left.bind (run row17457Orientation.signs 32 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295a985a8b4914392814031849042503240431097a58295a985a875a8b491439762ba42928140318490425043108695985342538053405391434031435021505130))).map Grid.toRows)
private def box17457_0_gram9_run0 : Option (Grid 12) := box17457_0_gram9_run0Rows.map Grid.ofRows
private theorem box17457_0_gram9_run0_eq : (box17457_0_gram8_left.bind (run row17457Orientation.signs 32 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295a985a8b4914392814031849042503240431097a58295a985a875a8b491439762ba42928140318490425043108695985342538053405391434031435021505130)) = box17457_0_gram9_run0 := by decide +kernel

private def box17457_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram9_run0.bind (run row17457Orientation.signs 32 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295))).map Grid.toRows)
private def box17457_0_gram9_run32 : Option (Grid 12) := box17457_0_gram9_run32Rows.map Grid.ofRows
private theorem box17457_0_gram9_run32_eq : (box17457_0_gram9_run0.bind (run row17457Orientation.signs 32 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295)) = box17457_0_gram9_run32 := by decide +kernel

private def box17457_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram9_run32.bind (run row17457Orientation.signs 13 0x82b78762b28182b7879586729762b2819281213082b797a58795))).map Grid.toRows)
private def box17457_0_gram9_run64 : Option (Grid 12) := box17457_0_gram9_run64Rows.map Grid.ofRows
private theorem box17457_0_gram9_run64_eq : (box17457_0_gram9_run32.bind (run row17457Orientation.signs 13 0x82b78762b28182b7879586729762b2819281213082b797a58795)) = box17457_0_gram9_run64 := by decide +kernel

private theorem box17457_0_gram9_run : box17457_0_gram8_left.bind (run row17457Orientation.signs 77 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295a985a8b4914392814031849042503240431097a58295a985a875a8b491439762ba42928140318490425043108695985342538053405391434031435021505130) = box17457_0_gram9_run64 :=
  run_from_eq row17457Orientation.signs 32 45 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295a985a8b4914392814031849042503240431097a58295a985a875a8b491439762ba42928140318490425043108695985342538053405391434031435021505130 box17457_0_gram9_run0_eq (run_from_eq row17457Orientation.signs 32 13 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295 box17457_0_gram9_run32_eq (box17457_0_gram9_run64_eq))

def box17457_0_gram9 : Tree 12 := .close 77 0x82b78762b28182b7879586729762b2819281213082b797a58795a985a875a8b487b29762ba42b281928184903240213097a587958295a985a875a8b491439762ba42b2819281403184904250324021304310b28797a587958295a985a8b4914392814031849042503240431097a58295a985a875a8b491439762ba42928140318490425043108695985342538053405391434031435021505130
private theorem box17457_0_gram9_checked : box17457_0_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram9_run (by decide +kernel)

private def box17457_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram8_right.bind (run row17457Orientation.signs 5 0x92656520659098539053))).map Grid.toRows)
private def box17457_0_gram10_run0 : Option (Grid 12) := box17457_0_gram10_run0Rows.map Grid.ofRows
private theorem box17457_0_gram10_run0_eq : (box17457_0_gram8_right.bind (run row17457Orientation.signs 5 0x92656520659098539053)) = box17457_0_gram10_run0 := by decide +kernel

private theorem box17457_0_gram10_run : box17457_0_gram8_right.bind (run row17457Orientation.signs 5 0x92656520659098539053) = box17457_0_gram10_run0 :=
  box17457_0_gram10_run0_eq

private def box17457_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram10_run0 0 0 0 5 (94380824763356) false).map Grid.toRows)
private def box17457_0_gram10_left : Option (Grid 12) := box17457_0_gram10_leftRows.map Grid.ofRows
private theorem box17457_0_gram10_left_eq : splitChild? row17457Orientation.signs box17457_0_gram10_run0 0 0 0 5 (94380824763356) false = box17457_0_gram10_left := by decide +kernel

private def box17457_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram10_run0 0 0 0 5 (94380824763356) true).map Grid.toRows)
private def box17457_0_gram10_right : Option (Grid 12) := box17457_0_gram10_rightRows.map Grid.ofRows
private theorem box17457_0_gram10_right_eq : splitChild? row17457Orientation.signs box17457_0_gram10_run0 0 0 0 5 (94380824763356) true = box17457_0_gram10_right := by decide +kernel

private def box17457_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram10_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590))).map Grid.toRows)
private def box17457_0_gram11_run0 : Option (Grid 12) := box17457_0_gram11_run0Rows.map Grid.ofRows
private theorem box17457_0_gram11_run0_eq : (box17457_0_gram10_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590)) = box17457_0_gram11_run0 := by decide +kernel

private theorem box17457_0_gram11_run : box17457_0_gram10_left.bind (run row17457Orientation.signs 12 0x60a5a0757562706260526590765065209053705260526590) = box17457_0_gram11_run0 :=
  box17457_0_gram11_run0_eq

def box17457_0_gram11 : Tree 12 := .close 12 0x60a5a0757562706260526590765065209053705260526590
private theorem box17457_0_gram11_checked : box17457_0_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram11_run (by decide +kernel)

private def box17457_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram10_right.bind (run row17457Orientation.signs 21 0x82b78762b28186907650213082b78795869597626590765092503250321090538053b281215051306520))).map Grid.toRows)
private def box17457_0_gram12_run0 : Option (Grid 12) := box17457_0_gram12_run0Rows.map Grid.ofRows
private theorem box17457_0_gram12_run0_eq : (box17457_0_gram10_right.bind (run row17457Orientation.signs 21 0x82b78762b28186907650213082b78795869597626590765092503250321090538053b281215051306520)) = box17457_0_gram12_run0 := by decide +kernel

private theorem box17457_0_gram12_run : box17457_0_gram10_right.bind (run row17457Orientation.signs 21 0x82b78762b28186907650213082b78795869597626590765092503250321090538053b281215051306520) = box17457_0_gram12_run0 :=
  box17457_0_gram12_run0_eq

def box17457_0_gram12 : Tree 12 := .close 21 0x82b78762b28186907650213082b78795869597626590765092503250321090538053b281215051306520
private theorem box17457_0_gram12_checked : box17457_0_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram12_run (by decide +kernel)

def box17457_0_gram10 : Tree 12 := .split 5 0x92656520659098539053 0 5 (94380824763356) box17457_0_gram11 box17457_0_gram12
private theorem box17457_0_gram10_checked : box17457_0_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box17457_0_gram10_run box17457_0_gram10_left_eq box17457_0_gram10_right_eq box17457_0_gram11_checked box17457_0_gram12_checked

def box17457_0_gram8 : Tree 12 := .split 2 0x76503280 3 5 (-85065168438236) box17457_0_gram9 box17457_0_gram10
private theorem box17457_0_gram8_checked : box17457_0_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_0_gram8_run box17457_0_gram8_left_eq box17457_0_gram8_right_eq box17457_0_gram9_checked box17457_0_gram10_checked

def box17457_0_gram6 : Tree 12 := .split 0 0x0 0 5 (77440947694246) box17457_0_gram7 box17457_0_gram8
private theorem box17457_0_gram6_checked : box17457_0_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box17457_0_gram6_run box17457_0_gram6_left_eq box17457_0_gram6_right_eq box17457_0_gram7_checked box17457_0_gram8_checked

private def box17457_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram5_right.bind (run row17457Orientation.signs 19 0x82b78762b28182b78762b28182b78762b2812130321086959853213032105398985321505130))).map Grid.toRows)
private def box17457_0_gram13_run0 : Option (Grid 12) := box17457_0_gram13_run0Rows.map Grid.ofRows
private theorem box17457_0_gram13_run0_eq : (box17457_0_gram5_right.bind (run row17457Orientation.signs 19 0x82b78762b28182b78762b28182b78762b2812130321086959853213032105398985321505130)) = box17457_0_gram13_run0 := by decide +kernel

private theorem box17457_0_gram13_run : box17457_0_gram5_right.bind (run row17457Orientation.signs 19 0x82b78762b28182b78762b28182b78762b2812130321086959853213032105398985321505130) = box17457_0_gram13_run0 :=
  box17457_0_gram13_run0_eq

def box17457_0_gram13 : Tree 12 := .close 19 0x82b78762b28182b78762b28182b78762b2812130321086959853213032105398985321505130
private theorem box17457_0_gram13_checked : box17457_0_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram13_run (by decide +kernel)

def box17457_0_gram5 : Tree 12 := .split 6 0x765065205062705260526590 3 5 (-61246738316794) box17457_0_gram6 box17457_0_gram13
private theorem box17457_0_gram5_checked : box17457_0_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box17457_0_gram5_run box17457_0_gram5_left_eq box17457_0_gram5_right_eq box17457_0_gram6_checked box17457_0_gram13_checked

private def box17457_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram4_right.bind (run row17457Orientation.signs 2 0x86956590))).map Grid.toRows)
private def box17457_0_gram14_run0 : Option (Grid 12) := box17457_0_gram14_run0Rows.map Grid.ofRows
private theorem box17457_0_gram14_run0_eq : (box17457_0_gram4_right.bind (run row17457Orientation.signs 2 0x86956590)) = box17457_0_gram14_run0 := by decide +kernel

private theorem box17457_0_gram14_run : box17457_0_gram4_right.bind (run row17457Orientation.signs 2 0x86956590) = box17457_0_gram14_run0 :=
  box17457_0_gram14_run0_eq

private def box17457_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram14_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box17457_0_gram14_left : Option (Grid 12) := box17457_0_gram14_leftRows.map Grid.ofRows
private theorem box17457_0_gram14_left_eq : splitChild? row17457Orientation.signs box17457_0_gram14_run0 0 0 3 5 (-61246738316794) false = box17457_0_gram14_left := by decide +kernel

private def box17457_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram14_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box17457_0_gram14_right : Option (Grid 12) := box17457_0_gram14_rightRows.map Grid.ofRows
private theorem box17457_0_gram14_right_eq : splitChild? row17457Orientation.signs box17457_0_gram14_run0 0 0 3 5 (-61246738316794) true = box17457_0_gram14_right := by decide +kernel

private def box17457_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram14_left.bind (run row17457Orientation.signs 8 0x40314310619450944031431042534053))).map Grid.toRows)
private def box17457_0_gram15_run0 : Option (Grid 12) := box17457_0_gram15_run0Rows.map Grid.ofRows
private theorem box17457_0_gram15_run0_eq : (box17457_0_gram14_left.bind (run row17457Orientation.signs 8 0x40314310619450944031431042534053)) = box17457_0_gram15_run0 := by decide +kernel

private theorem box17457_0_gram15_run : box17457_0_gram14_left.bind (run row17457Orientation.signs 8 0x40314310619450944031431042534053) = box17457_0_gram15_run0 :=
  box17457_0_gram15_run0_eq

private def box17457_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram15_run0 0 0 0 5 (142651091436883) false).map Grid.toRows)
private def box17457_0_gram15_left : Option (Grid 12) := box17457_0_gram15_leftRows.map Grid.ofRows
private theorem box17457_0_gram15_left_eq : splitChild? row17457Orientation.signs box17457_0_gram15_run0 0 0 0 5 (142651091436883) false = box17457_0_gram15_left := by decide +kernel

private def box17457_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram15_run0 0 0 0 5 (142651091436883) true).map Grid.toRows)
private def box17457_0_gram15_right : Option (Grid 12) := box17457_0_gram15_rightRows.map Grid.ofRows
private theorem box17457_0_gram15_right_eq : splitChild? row17457Orientation.signs box17457_0_gram15_run0 0 0 0 5 (142651091436883) true = box17457_0_gram15_right := by decide +kernel

private def box17457_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram15_left.bind (run row17457Orientation.signs 8 0x3240b287403164904250431040314310))).map Grid.toRows)
private def box17457_0_gram16_run0 : Option (Grid 12) := box17457_0_gram16_run0Rows.map Grid.ofRows
private theorem box17457_0_gram16_run0_eq : (box17457_0_gram15_left.bind (run row17457Orientation.signs 8 0x3240b287403164904250431040314310)) = box17457_0_gram16_run0 := by decide +kernel

private theorem box17457_0_gram16_run : box17457_0_gram15_left.bind (run row17457Orientation.signs 8 0x3240b287403164904250431040314310) = box17457_0_gram16_run0 :=
  box17457_0_gram16_run0_eq

private def box17457_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram16_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box17457_0_gram16_left : Option (Grid 12) := box17457_0_gram16_leftRows.map Grid.ofRows
private theorem box17457_0_gram16_left_eq : splitChild? row17457Orientation.signs box17457_0_gram16_run0 0 0 3 5 (-85065168438236) false = box17457_0_gram16_left := by decide +kernel

private def box17457_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram16_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box17457_0_gram16_right : Option (Grid 12) := box17457_0_gram16_rightRows.map Grid.ofRows
private theorem box17457_0_gram16_right_eq : splitChild? row17457Orientation.signs box17457_0_gram16_run0 0 0 3 5 (-85065168438236) true = box17457_0_gram16_right := by decide +kernel

private def box17457_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram16_left.bind (run row17457Orientation.signs 3 0x405340314350))).map Grid.toRows)
private def box17457_0_gram17_run0 : Option (Grid 12) := box17457_0_gram17_run0Rows.map Grid.ofRows
private theorem box17457_0_gram17_run0_eq : (box17457_0_gram16_left.bind (run row17457Orientation.signs 3 0x405340314350)) = box17457_0_gram17_run0 := by decide +kernel

private theorem box17457_0_gram17_run : box17457_0_gram16_left.bind (run row17457Orientation.signs 3 0x405340314350) = box17457_0_gram17_run0 :=
  box17457_0_gram17_run0_eq

def box17457_0_gram17 : Tree 12 := .close 3 0x405340314350
private theorem box17457_0_gram17_checked : box17457_0_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram17_run (by decide +kernel)

private def box17457_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram16_right.bind (run row17457Orientation.signs 2 0x98538053))).map Grid.toRows)
private def box17457_0_gram18_run0 : Option (Grid 12) := box17457_0_gram18_run0Rows.map Grid.ofRows
private theorem box17457_0_gram18_run0_eq : (box17457_0_gram16_right.bind (run row17457Orientation.signs 2 0x98538053)) = box17457_0_gram18_run0 := by decide +kernel

private theorem box17457_0_gram18_run : box17457_0_gram16_right.bind (run row17457Orientation.signs 2 0x98538053) = box17457_0_gram18_run0 :=
  box17457_0_gram18_run0_eq

private def box17457_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram18_run0 0 0 0 5 (126985896634674) false).map Grid.toRows)
private def box17457_0_gram18_left : Option (Grid 12) := box17457_0_gram18_leftRows.map Grid.ofRows
private theorem box17457_0_gram18_left_eq : splitChild? row17457Orientation.signs box17457_0_gram18_run0 0 0 0 5 (126985896634674) false = box17457_0_gram18_left := by decide +kernel

private def box17457_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_0_gram18_run0 0 0 0 5 (126985896634674) true).map Grid.toRows)
private def box17457_0_gram18_right : Option (Grid 12) := box17457_0_gram18_rightRows.map Grid.ofRows
private theorem box17457_0_gram18_right_eq : splitChild? row17457Orientation.signs box17457_0_gram18_run0 0 0 0 5 (126985896634674) true = box17457_0_gram18_right := by decide +kernel

private def box17457_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram18_left.bind (run row17457Orientation.signs 32 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b2814031432186906590649091806180765042503240b287904387b28132b0918091b981403143218690659042503240b287b985b943b5439143904387b2b0727052b2814031b32143214250215051405130))).map Grid.toRows)
private def box17457_0_gram19_run0 : Option (Grid 12) := box17457_0_gram19_run0Rows.map Grid.ofRows
private theorem box17457_0_gram19_run0_eq : (box17457_0_gram18_left.bind (run row17457Orientation.signs 32 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b2814031432186906590649091806180765042503240b287904387b28132b0918091b981403143218690659042503240b287b985b943b5439143904387b2b0727052b2814031b32143214250215051405130)) = box17457_0_gram19_run0 := by decide +kernel

private def box17457_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram19_run0.bind (run row17457Orientation.signs 32 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b28140314321869065906490918061807650))).map Grid.toRows)
private def box17457_0_gram19_run32 : Option (Grid 12) := box17457_0_gram19_run32Rows.map Grid.ofRows
private theorem box17457_0_gram19_run32_eq : (box17457_0_gram19_run0.bind (run row17457Orientation.signs 32 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b28140314321869065906490918061807650)) = box17457_0_gram19_run32 := by decide +kernel

private theorem box17457_0_gram19_run : box17457_0_gram18_left.bind (run row17457Orientation.signs 64 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b2814031432186906590649091806180765042503240b287904387b28132b0918091b981403143218690659042503240b287b985b943b5439143904387b2b0727052b2814031b32143214250215051405130) = box17457_0_gram19_run32 :=
  run_from_eq row17457Orientation.signs 32 32 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b2814031432186906590649091806180765042503240b287904387b28132b0918091b981403143218690659042503240b287b985b943b5439143904387b2b0727052b2814031b32143214250215051405130 box17457_0_gram19_run0_eq (box17457_0_gram19_run32_eq)

def box17457_0_gram19 : Tree 12 := .close 64 0xb1969143b672b642b981b28143216490819091802180765061b9b28780b6b086b0949143904387b2b672b642b981b2814031432186906590649091806180765042503240b287904387b28132b0918091b981403143218690659042503240b287b985b943b5439143904387b2b0727052b2814031b32143214250215051405130
private theorem box17457_0_gram19_checked : box17457_0_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box17457_0_gram19_run (by decide +kernel)

private def box17457_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram18_right.bind (run row17457Orientation.signs 32 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310a2b7b287a1b58695b985b094b154b98380534053b943b543904387b2b672b07260524052b64276428132b581b281ba514031b321659043504250215051405130))).map Grid.toRows)
private def box17457_0_gram20_run0 : Option (Grid 12) := box17457_0_gram20_run0Rows.map Grid.ofRows
private theorem box17457_0_gram20_run0_eq : (box17457_0_gram18_right.bind (run row17457Orientation.signs 32 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310a2b7b287a1b58695b985b094b154b98380534053b943b543904387b2b672b07260524052b64276428132b581b281ba514031b321659043504250215051405130)) = box17457_0_gram20_run0 := by decide +kernel

private def box17457_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram20_run0.bind (run row17457Orientation.signs 23 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310))).map Grid.toRows)
private def box17457_0_gram20_run32 : Option (Grid 12) := box17457_0_gram20_run32Rows.map Grid.ofRows
private theorem box17457_0_gram20_run32_eq : (box17457_0_gram20_run0.bind (run row17457Orientation.signs 23 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310)) = box17457_0_gram20_run32 := by decide +kernel

private theorem box17457_0_gram20_run : box17457_0_gram18_right.bind (run row17457Orientation.signs 55 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310a2b7b287a1b58695b985b094b154b98380534053b943b543904387b2b672b07260524052b64276428132b581b281ba514031b321659043504250215051405130) = box17457_0_gram20_run32 :=
  run_from_eq row17457Orientation.signs 32 23 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310a2b7b287a1b58695b985b094b154b98380534053b943b543904387b2b672b07260524052b64276428132b581b281ba514031b321659043504250215051405130 box17457_0_gram20_run0_eq (box17457_0_gram20_run32_eq)

def box17457_0_gram20 : Tree 12 := .close 55 0xa086a095a9b4a8b484538053ba72843286b1b281ba51a241a04186b0b69086906180425021505340514021404310a2b7b287a1b58695b985b094b154b98380534053b943b543904387b2b672b07260524052b64276428132b581b281ba514031b321659043504250215051405130
private theorem box17457_0_gram20_checked : box17457_0_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram20_run (by decide +kernel)

def box17457_0_gram18 : Tree 12 := .split 2 0x98538053 0 5 (126985896634674) box17457_0_gram19 box17457_0_gram20
private theorem box17457_0_gram18_checked : box17457_0_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box17457_0_gram18_run box17457_0_gram18_left_eq box17457_0_gram18_right_eq box17457_0_gram19_checked box17457_0_gram20_checked

def box17457_0_gram16 : Tree 12 := .split 8 0x3240b287403164904250431040314310 3 5 (-85065168438236) box17457_0_gram17 box17457_0_gram18
private theorem box17457_0_gram16_checked : box17457_0_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box17457_0_gram16_run box17457_0_gram16_left_eq box17457_0_gram16_right_eq box17457_0_gram17_checked box17457_0_gram18_checked

private def box17457_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram15_right.bind (run row17457Orientation.signs 1 0x4350))).map Grid.toRows)
private def box17457_0_gram21_run0 : Option (Grid 12) := box17457_0_gram21_run0Rows.map Grid.ofRows
private theorem box17457_0_gram21_run0_eq : (box17457_0_gram15_right.bind (run row17457Orientation.signs 1 0x4350)) = box17457_0_gram21_run0 := by decide +kernel

private theorem box17457_0_gram21_run : box17457_0_gram15_right.bind (run row17457Orientation.signs 1 0x4350) = box17457_0_gram21_run0 :=
  box17457_0_gram21_run0_eq

def box17457_0_gram21 : Tree 12 := .close 1 0x4350
private theorem box17457_0_gram21_checked : box17457_0_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram21_run (by decide +kernel)

def box17457_0_gram15 : Tree 12 := .split 8 0x40314310619450944031431042534053 0 5 (142651091436883) box17457_0_gram16 box17457_0_gram21
private theorem box17457_0_gram15_checked : box17457_0_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box17457_0_gram15_run box17457_0_gram15_left_eq box17457_0_gram15_right_eq box17457_0_gram16_checked box17457_0_gram21_checked

private def box17457_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram14_right.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b2814031918021803240431053988193985380534053914342b18091b281403184902180431053988193985342538053405340313280918043105398b287b985985380534053b5439143b0825398985353989853))).map Grid.toRows)
private def box17457_0_gram22_run0 : Option (Grid 12) := box17457_0_gram22_run0Rows.map Grid.ofRows
private theorem box17457_0_gram22_run0_eq : (box17457_0_gram14_right.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b2814031918021803240431053988193985380534053914342b18091b281403184902180431053988193985342538053405340313280918043105398b287b985985380534053b5439143b0825398985353989853)) = box17457_0_gram22_run0 := by decide +kernel

private def box17457_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram22_run0.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b281403191802180324043105398819398538053))).map Grid.toRows)
private def box17457_0_gram22_run32 : Option (Grid 12) := box17457_0_gram22_run32Rows.map Grid.ofRows
private theorem box17457_0_gram22_run32_eq : (box17457_0_gram22_run0.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b281403191802180324043105398819398538053)) = box17457_0_gram22_run32 := by decide +kernel

private def box17457_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram22_run32.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b287829581939853925342538053))).map Grid.toRows)
private def box17457_0_gram22_run64 : Option (Grid 12) := box17457_0_gram22_run64Rows.map Grid.ofRows
private theorem box17457_0_gram22_run64_eq : (box17457_0_gram22_run32.bind (run row17457Orientation.signs 32 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b287829581939853925342538053)) = box17457_0_gram22_run64 := by decide +kernel

private def box17457_0_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_0_gram22_run64.bind (run row17457Orientation.signs 27 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287))).map Grid.toRows)
private def box17457_0_gram22_run96 : Option (Grid 12) := box17457_0_gram22_run96Rows.map Grid.ofRows
private theorem box17457_0_gram22_run96_eq : (box17457_0_gram22_run64.bind (run row17457Orientation.signs 27 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287)) = box17457_0_gram22_run96 := by decide +kernel

private theorem box17457_0_gram22_run : box17457_0_gram14_right.bind (run row17457Orientation.signs 123 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b2814031918021803240431053988193985380534053914342b18091b281403184902180431053988193985342538053405340313280918043105398b287b985985380534053b5439143b0825398985353989853) = box17457_0_gram22_run96 :=
  run_from_eq row17457Orientation.signs 32 91 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b2814031918021803240431053988193985380534053914342b18091b281403184902180431053988193985342538053405340313280918043105398b287b985985380534053b5439143b0825398985353989853 box17457_0_gram22_run0_eq (run_from_eq row17457Orientation.signs 32 59 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b281403191802180324043105398819398538053 box17457_0_gram22_run32_eq (run_from_eq row17457Orientation.signs 32 27 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b287829581939853925342538053 box17457_0_gram22_run64_eq (box17457_0_gram22_run96_eq)))

def box17457_0_gram22 : Tree 12 := .close 123 0x876287b186b0b6908690b680718070b882b780b6b086b094819387b276a2b6728762b6428091b981b28186906490768091802180b287a28682959485a8b48193985384539253425380534053914387b2ba428091b28140318690918021803240712043105398a2b7b2878295819398539253425380534053914387b28091b2819281403191802180324043105398b28781939853425380534053914387b2ba428091b2814031918021803240431053988193985380534053914342b18091b281403184902180431053988193985342538053405340313280918043105398b287b985985380534053b5439143b0825398985353989853
private theorem box17457_0_gram22_checked : box17457_0_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box17457_0_gram22_run (by decide +kernel)

def box17457_0_gram14 : Tree 12 := .split 2 0x86956590 3 5 (-61246738316794) box17457_0_gram15 box17457_0_gram22
private theorem box17457_0_gram14_checked : box17457_0_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_0_gram14_run box17457_0_gram14_left_eq box17457_0_gram14_right_eq box17457_0_gram15_checked box17457_0_gram22_checked

def box17457_0_gram4 : Tree 12 := .split 1 0x9853 0 5 (111320701832466) box17457_0_gram5 box17457_0_gram14
private theorem box17457_0_gram4_checked : box17457_0_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_0_gram4_run box17457_0_gram4_left_eq box17457_0_gram4_right_eq box17457_0_gram5_checked box17457_0_gram14_checked

def box17457_0_gram0 : Tree 12 := .split 4 0x403143912130a094 3 5 (-108883598559678) box17457_0_gram1 box17457_0_gram4
private theorem box17457_0_gram0_checked : box17457_0_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_0_start = true :=
  Tree.checkToFrom_split_eq box17457_0_gram0_run box17457_0_gram0_left_eq box17457_0_gram0_right_eq box17457_0_gram1_checked box17457_0_gram4_checked

def box17457_0 : CoherenceTree 12 := .box box17457_0_gram0

theorem box17457_0_checked : box17457_0.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17457_0_gram0)
    box17457_0_start_eq box17457_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
