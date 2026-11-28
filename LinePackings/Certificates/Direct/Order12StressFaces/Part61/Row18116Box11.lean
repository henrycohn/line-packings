module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box18116_11_start : Option (Grid 12) := box18116_11_startRows.map Grid.ofRows
private theorem box18116_11_start_eq : (some (angleStart row18116Pattern row18116Cuts (207851678114774, 208221114021707))) = box18116_11_start := by decide +kernel

private def box18116_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_start.bind (run row18116Orientation.signs 22 0x423121303210215321303210423021303210a39474932153904354a174818371325180417531723021303210))).map Grid.toRows)
private def box18116_11_gram0_run0 : Option (Grid 12) := box18116_11_gram0_run0Rows.map Grid.ofRows
private theorem box18116_11_gram0_run0_eq : (box18116_11_start.bind (run row18116Orientation.signs 22 0x423121303210215321303210423021303210a39474932153904354a174818371325180417531723021303210)) = box18116_11_gram0_run0 := by decide +kernel

private theorem box18116_11_gram0_run : box18116_11_start.bind (run row18116Orientation.signs 22 0x423121303210215321303210423021303210a39474932153904354a174818371325180417531723021303210) = box18116_11_gram0_run0 :=
  box18116_11_gram0_run0_eq

private def box18116_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram0_run0 0 0 0 6 (105772743005010) false).map Grid.toRows)
private def box18116_11_gram0_left : Option (Grid 12) := box18116_11_gram0_leftRows.map Grid.ofRows
private theorem box18116_11_gram0_left_eq : splitChild? row18116Orientation.signs box18116_11_gram0_run0 0 0 0 6 (105772743005010) false = box18116_11_gram0_left := by decide +kernel

private def box18116_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram0_run0 0 0 0 6 (105772743005010) true).map Grid.toRows)
private def box18116_11_gram0_right : Option (Grid 12) := box18116_11_gram0_rightRows.map Grid.ofRows
private theorem box18116_11_gram0_right_eq : splitChild? row18116Orientation.signs box18116_11_gram0_run0 0 0 0 6 (105772743005010) true = box18116_11_gram0_right := by decide +kernel

private def box18116_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram0_left.bind (run row18116Orientation.signs 16 0xa05254103210a254215350212130421032102153213032102153213063203210))).map Grid.toRows)
private def box18116_11_gram1_run0 : Option (Grid 12) := box18116_11_gram1_run0Rows.map Grid.ofRows
private theorem box18116_11_gram1_run0_eq : (box18116_11_gram0_left.bind (run row18116Orientation.signs 16 0xa05254103210a254215350212130421032102153213032102153213063203210)) = box18116_11_gram1_run0 := by decide +kernel

private theorem box18116_11_gram1_run : box18116_11_gram0_left.bind (run row18116Orientation.signs 16 0xa05254103210a254215350212130421032102153213032102153213063203210) = box18116_11_gram1_run0 :=
  box18116_11_gram1_run0_eq

private def box18116_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram1_run0 0 0 4 6 (-128184864344514) false).map Grid.toRows)
private def box18116_11_gram1_left : Option (Grid 12) := box18116_11_gram1_leftRows.map Grid.ofRows
private theorem box18116_11_gram1_left_eq : splitChild? row18116Orientation.signs box18116_11_gram1_run0 0 0 4 6 (-128184864344514) false = box18116_11_gram1_left := by decide +kernel

private def box18116_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram1_run0 0 0 4 6 (-128184864344514) true).map Grid.toRows)
private def box18116_11_gram1_right : Option (Grid 12) := box18116_11_gram1_rightRows.map Grid.ofRows
private theorem box18116_11_gram1_right_eq : splitChild? row18116Orientation.signs box18116_11_gram1_run0 0 0 4 6 (-128184864344514) true = box18116_11_gram1_right := by decide +kernel

private def box18116_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram1_left.bind (run row18116Orientation.signs 1 0x6384))).map Grid.toRows)
private def box18116_11_gram2_run0 : Option (Grid 12) := box18116_11_gram2_run0Rows.map Grid.ofRows
private theorem box18116_11_gram2_run0_eq : (box18116_11_gram1_left.bind (run row18116Orientation.signs 1 0x6384)) = box18116_11_gram2_run0 := by decide +kernel

private theorem box18116_11_gram2_run : box18116_11_gram1_left.bind (run row18116Orientation.signs 1 0x6384) = box18116_11_gram2_run0 :=
  box18116_11_gram2_run0_eq

private def box18116_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram2_run0 0 0 0 6 (65634356705054) false).map Grid.toRows)
private def box18116_11_gram2_left : Option (Grid 12) := box18116_11_gram2_leftRows.map Grid.ofRows
private theorem box18116_11_gram2_left_eq : splitChild? row18116Orientation.signs box18116_11_gram2_run0 0 0 0 6 (65634356705054) false = box18116_11_gram2_left := by decide +kernel

private def box18116_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram2_run0 0 0 0 6 (65634356705054) true).map Grid.toRows)
private def box18116_11_gram2_right : Option (Grid 12) := box18116_11_gram2_rightRows.map Grid.ofRows
private theorem box18116_11_gram2_right_eq : splitChild? row18116Orientation.signs box18116_11_gram2_run0 0 0 0 6 (65634356705054) true = box18116_11_gram2_right := by decide +kernel

private def box18116_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram2_left.bind (run row18116Orientation.signs 10 0x6084806464808096608480966084809690636320))).map Grid.toRows)
private def box18116_11_gram3_run0 : Option (Grid 12) := box18116_11_gram3_run0Rows.map Grid.ofRows
private theorem box18116_11_gram3_run0_eq : (box18116_11_gram2_left.bind (run row18116Orientation.signs 10 0x6084806464808096608480966084809690636320)) = box18116_11_gram3_run0 := by decide +kernel

private theorem box18116_11_gram3_run : box18116_11_gram2_left.bind (run row18116Orientation.signs 10 0x6084806464808096608480966084809690636320) = box18116_11_gram3_run0 :=
  box18116_11_gram3_run0_eq

def box18116_11_gram3 : Tree 12 := .close 10 0x6084806464808096608480966084809690636320
private theorem box18116_11_gram3_checked : box18116_11_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_11_gram3_run (by decide +kernel)

private def box18116_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320))).map Grid.toRows)
private def box18116_11_gram4_run0 : Option (Grid 12) := box18116_11_gram4_run0Rows.map Grid.ofRows
private theorem box18116_11_gram4_run0_eq : (box18116_11_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320)) = box18116_11_gram4_run0 := by decide +kernel

private theorem box18116_11_gram4_run : box18116_11_gram2_right.bind (run row18116Orientation.signs 3 0x653265206320) = box18116_11_gram4_run0 :=
  box18116_11_gram4_run0_eq

private def box18116_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram4_run0 0 0 4 6 (-168202989183111) false).map Grid.toRows)
private def box18116_11_gram4_left : Option (Grid 12) := box18116_11_gram4_leftRows.map Grid.ofRows
private theorem box18116_11_gram4_left_eq : splitChild? row18116Orientation.signs box18116_11_gram4_run0 0 0 4 6 (-168202989183111) false = box18116_11_gram4_left := by decide +kernel

private def box18116_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram4_run0 0 0 4 6 (-168202989183111) true).map Grid.toRows)
private def box18116_11_gram4_right : Option (Grid 12) := box18116_11_gram4_rightRows.map Grid.ofRows
private theorem box18116_11_gram4_right_eq : splitChild? row18116Orientation.signs box18116_11_gram4_run0 0 0 4 6 (-168202989183111) true = box18116_11_gram4_right := by decide +kernel

private theorem box18116_11_gram5_run : box18116_11_gram4_left.bind (run row18116Orientation.signs 0 0x0) = box18116_11_gram4_left :=
  run_from_zero row18116Orientation.signs 0 box18116_11_gram4_left

private def box18116_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram4_left 0 0 0 6 (85703549855032) false).map Grid.toRows)
private def box18116_11_gram5_left : Option (Grid 12) := box18116_11_gram5_leftRows.map Grid.ofRows
private theorem box18116_11_gram5_left_eq : splitChild? row18116Orientation.signs box18116_11_gram4_left 0 0 0 6 (85703549855032) false = box18116_11_gram5_left := by decide +kernel

private def box18116_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram4_left 0 0 0 6 (85703549855032) true).map Grid.toRows)
private def box18116_11_gram5_right : Option (Grid 12) := box18116_11_gram5_rightRows.map Grid.ofRows
private theorem box18116_11_gram5_right_eq : splitChild? row18116Orientation.signs box18116_11_gram4_left 0 0 0 6 (85703549855032) true = box18116_11_gram5_right := by decide +kernel

private def box18116_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram5_left.bind (run row18116Orientation.signs 4 0x8640809690648064))).map Grid.toRows)
private def box18116_11_gram6_run0 : Option (Grid 12) := box18116_11_gram6_run0Rows.map Grid.ofRows
private theorem box18116_11_gram6_run0_eq : (box18116_11_gram5_left.bind (run row18116Orientation.signs 4 0x8640809690648064)) = box18116_11_gram6_run0 := by decide +kernel

private theorem box18116_11_gram6_run : box18116_11_gram5_left.bind (run row18116Orientation.signs 4 0x8640809690648064) = box18116_11_gram6_run0 :=
  box18116_11_gram6_run0_eq

def box18116_11_gram6 : Tree 12 := .close 4 0x8640809690648064
private theorem box18116_11_gram6_checked : box18116_11_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_11_gram6_run (by decide +kernel)

private def box18116_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram5_right.bind (run row18116Orientation.signs 2 0x65326320))).map Grid.toRows)
private def box18116_11_gram7_run0 : Option (Grid 12) := box18116_11_gram7_run0Rows.map Grid.ofRows
private theorem box18116_11_gram7_run0_eq : (box18116_11_gram5_right.bind (run row18116Orientation.signs 2 0x65326320)) = box18116_11_gram7_run0 := by decide +kernel

private theorem box18116_11_gram7_run : box18116_11_gram5_right.bind (run row18116Orientation.signs 2 0x65326320) = box18116_11_gram7_run0 :=
  box18116_11_gram7_run0_eq

private def box18116_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram7_run0 0 0 4 6 (-188212051602409) false).map Grid.toRows)
private def box18116_11_gram7_left : Option (Grid 12) := box18116_11_gram7_leftRows.map Grid.ofRows
private theorem box18116_11_gram7_left_eq : splitChild? row18116Orientation.signs box18116_11_gram7_run0 0 0 4 6 (-188212051602409) false = box18116_11_gram7_left := by decide +kernel

private def box18116_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram7_run0 0 0 4 6 (-188212051602409) true).map Grid.toRows)
private def box18116_11_gram7_right : Option (Grid 12) := box18116_11_gram7_rightRows.map Grid.ofRows
private theorem box18116_11_gram7_right_eq : splitChild? row18116Orientation.signs box18116_11_gram7_run0 0 0 4 6 (-188212051602409) true = box18116_11_gram7_right := by decide +kernel

private def box18116_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram7_left.bind (run row18116Orientation.signs 4 0x9084986490648064))).map Grid.toRows)
private def box18116_11_gram8_run0 : Option (Grid 12) := box18116_11_gram8_run0Rows.map Grid.ofRows
private theorem box18116_11_gram8_run0_eq : (box18116_11_gram7_left.bind (run row18116Orientation.signs 4 0x9084986490648064)) = box18116_11_gram8_run0 := by decide +kernel

private theorem box18116_11_gram8_run : box18116_11_gram7_left.bind (run row18116Orientation.signs 4 0x9084986490648064) = box18116_11_gram8_run0 :=
  box18116_11_gram8_run0_eq

def box18116_11_gram8 : Tree 12 := .close 4 0x9084986490648064
private theorem box18116_11_gram8_checked : box18116_11_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box18116_11_gram8_run (by decide +kernel)

private def box18116_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram7_right.bind (run row18116Orientation.signs 3 0x205150415460))).map Grid.toRows)
private def box18116_11_gram9_run0 : Option (Grid 12) := box18116_11_gram9_run0Rows.map Grid.ofRows
private theorem box18116_11_gram9_run0_eq : (box18116_11_gram7_right.bind (run row18116Orientation.signs 3 0x205150415460)) = box18116_11_gram9_run0 := by decide +kernel

private theorem box18116_11_gram9_run : box18116_11_gram7_right.bind (run row18116Orientation.signs 3 0x205150415460) = box18116_11_gram9_run0 :=
  box18116_11_gram9_run0_eq

def box18116_11_gram9 : Tree 12 := .close 3 0x205150415460
private theorem box18116_11_gram9_checked : box18116_11_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram9_run (by decide +kernel)

def box18116_11_gram7 : Tree 12 := .split 2 0x65326320 4 6 (-188212051602409) box18116_11_gram8 box18116_11_gram9
private theorem box18116_11_gram7_checked : box18116_11_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box18116_11_gram7_run box18116_11_gram7_left_eq box18116_11_gram7_right_eq box18116_11_gram8_checked box18116_11_gram9_checked

def box18116_11_gram5 : Tree 12 := .split 0 0x0 0 6 (85703549855032) box18116_11_gram6 box18116_11_gram7
private theorem box18116_11_gram5_checked : box18116_11_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram5_run box18116_11_gram5_left_eq box18116_11_gram5_right_eq box18116_11_gram6_checked box18116_11_gram7_checked

private def box18116_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram4_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540))).map Grid.toRows)
private def box18116_11_gram10_run0 : Option (Grid 12) := box18116_11_gram10_run0Rows.map Grid.ofRows
private theorem box18116_11_gram10_run0_eq : (box18116_11_gram4_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540)) = box18116_11_gram10_run0 := by decide +kernel

private theorem box18116_11_gram10_run : box18116_11_gram4_right.bind (run row18116Orientation.signs 8 0x60949064906363526052504154606540) = box18116_11_gram10_run0 :=
  box18116_11_gram10_run0_eq

def box18116_11_gram10 : Tree 12 := .close 8 0x60949064906363526052504154606540
private theorem box18116_11_gram10_checked : box18116_11_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram10_run (by decide +kernel)

def box18116_11_gram4 : Tree 12 := .split 3 0x653265206320 4 6 (-168202989183111) box18116_11_gram5 box18116_11_gram10
private theorem box18116_11_gram4_checked : box18116_11_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box18116_11_gram4_run box18116_11_gram4_left_eq box18116_11_gram4_right_eq box18116_11_gram5_checked box18116_11_gram10_checked

def box18116_11_gram2 : Tree 12 := .split 1 0x6384 0 6 (65634356705054) box18116_11_gram3 box18116_11_gram4
private theorem box18116_11_gram2_checked : box18116_11_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram2_run box18116_11_gram2_left_eq box18116_11_gram2_right_eq box18116_11_gram3_checked box18116_11_gram4_checked

private def box18116_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram1_right.bind (run row18116Orientation.signs 15 0x9086807690a460a4a694a084a964986480647064647363526052a6406540))).map Grid.toRows)
private def box18116_11_gram11_run0 : Option (Grid 12) := box18116_11_gram11_run0Rows.map Grid.ofRows
private theorem box18116_11_gram11_run0_eq : (box18116_11_gram1_right.bind (run row18116Orientation.signs 15 0x9086807690a460a4a694a084a964986480647064647363526052a6406540)) = box18116_11_gram11_run0 := by decide +kernel

private theorem box18116_11_gram11_run : box18116_11_gram1_right.bind (run row18116Orientation.signs 15 0x9086807690a460a4a694a084a964986480647064647363526052a6406540) = box18116_11_gram11_run0 :=
  box18116_11_gram11_run0_eq

def box18116_11_gram11 : Tree 12 := .close 15 0x9086807690a460a4a694a084a964986480647064647363526052a6406540
private theorem box18116_11_gram11_checked : box18116_11_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram11_run (by decide +kernel)

def box18116_11_gram1 : Tree 12 := .split 16 0xa05254103210a254215350212130421032102153213032102153213063203210 4 6 (-128184864344514) box18116_11_gram2 box18116_11_gram11
private theorem box18116_11_gram1_checked : box18116_11_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram1_run box18116_11_gram1_left_eq box18116_11_gram1_right_eq box18116_11_gram2_checked box18116_11_gram11_checked

private def box18116_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram0_right.bind (run row18116Orientation.signs 32 0x2130541042103210639797632153615260526532502121303210639797632153213032106397976321532130321063979763215321303210639797632153639063203210))).map Grid.toRows)
private def box18116_11_gram12_run0 : Option (Grid 12) := box18116_11_gram12_run0Rows.map Grid.ofRows
private theorem box18116_11_gram12_run0_eq : (box18116_11_gram0_right.bind (run row18116Orientation.signs 32 0x2130541042103210639797632153615260526532502121303210639797632153213032106397976321532130321063979763215321303210639797632153639063203210)) = box18116_11_gram12_run0 := by decide +kernel

private def box18116_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram12_run0.bind (run row18116Orientation.signs 2 0x21305410))).map Grid.toRows)
private def box18116_11_gram12_run32 : Option (Grid 12) := box18116_11_gram12_run32Rows.map Grid.ofRows
private theorem box18116_11_gram12_run32_eq : (box18116_11_gram12_run0.bind (run row18116Orientation.signs 2 0x21305410)) = box18116_11_gram12_run32 := by decide +kernel

private theorem box18116_11_gram12_run : box18116_11_gram0_right.bind (run row18116Orientation.signs 34 0x2130541042103210639797632153615260526532502121303210639797632153213032106397976321532130321063979763215321303210639797632153639063203210) = box18116_11_gram12_run32 :=
  run_from_eq row18116Orientation.signs 32 2 0x2130541042103210639797632153615260526532502121303210639797632153213032106397976321532130321063979763215321303210639797632153639063203210 box18116_11_gram12_run0_eq (box18116_11_gram12_run32_eq)

private def box18116_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram12_run32 0 0 4 6 (-128184864344514) false).map Grid.toRows)
private def box18116_11_gram12_left : Option (Grid 12) := box18116_11_gram12_leftRows.map Grid.ofRows
private theorem box18116_11_gram12_left_eq : splitChild? row18116Orientation.signs box18116_11_gram12_run32 0 0 4 6 (-128184864344514) false = box18116_11_gram12_left := by decide +kernel

private def box18116_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram12_run32 0 0 4 6 (-128184864344514) true).map Grid.toRows)
private def box18116_11_gram12_right : Option (Grid 12) := box18116_11_gram12_rightRows.map Grid.ofRows
private theorem box18116_11_gram12_right_eq : splitChild? row18116Orientation.signs box18116_11_gram12_run32 0 0 4 6 (-128184864344514) true = box18116_11_gram12_right := by decide +kernel

private theorem box18116_11_gram13_run : box18116_11_gram12_left.bind (run row18116Orientation.signs 0 0x0) = box18116_11_gram12_left :=
  run_from_zero row18116Orientation.signs 0 box18116_11_gram12_left

private def box18116_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram12_left 0 0 0 6 (145910418618518) false).map Grid.toRows)
private def box18116_11_gram13_left : Option (Grid 12) := box18116_11_gram13_leftRows.map Grid.ofRows
private theorem box18116_11_gram13_left_eq : splitChild? row18116Orientation.signs box18116_11_gram12_left 0 0 0 6 (145910418618518) false = box18116_11_gram13_left := by decide +kernel

private def box18116_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram12_left 0 0 0 6 (145910418618518) true).map Grid.toRows)
private def box18116_11_gram13_right : Option (Grid 12) := box18116_11_gram13_rightRows.map Grid.ofRows
private theorem box18116_11_gram13_right_eq : splitChild? row18116Orientation.signs box18116_11_gram12_left 0 0 0 6 (145910418618518) true = box18116_11_gram13_right := by decide +kernel

private def box18116_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram13_left.bind (run row18116Orientation.signs 1 0x9263))).map Grid.toRows)
private def box18116_11_gram14_run0 : Option (Grid 12) := box18116_11_gram14_run0Rows.map Grid.ofRows
private theorem box18116_11_gram14_run0_eq : (box18116_11_gram13_left.bind (run row18116Orientation.signs 1 0x9263)) = box18116_11_gram14_run0 := by decide +kernel

private theorem box18116_11_gram14_run : box18116_11_gram13_left.bind (run row18116Orientation.signs 1 0x9263) = box18116_11_gram14_run0 :=
  box18116_11_gram14_run0_eq

private def box18116_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram14_run0 0 0 4 6 (-168202989183111) false).map Grid.toRows)
private def box18116_11_gram14_left : Option (Grid 12) := box18116_11_gram14_leftRows.map Grid.ofRows
private theorem box18116_11_gram14_left_eq : splitChild? row18116Orientation.signs box18116_11_gram14_run0 0 0 4 6 (-168202989183111) false = box18116_11_gram14_left := by decide +kernel

private def box18116_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram14_run0 0 0 4 6 (-168202989183111) true).map Grid.toRows)
private def box18116_11_gram14_right : Option (Grid 12) := box18116_11_gram14_rightRows.map Grid.ofRows
private theorem box18116_11_gram14_right_eq : splitChild? row18116Orientation.signs box18116_11_gram14_run0 0 0 4 6 (-168202989183111) true = box18116_11_gram14_right := by decide +kernel

private def box18116_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram14_left.bind (run row18116Orientation.signs 8 0x90416194913282769864926372636340))).map Grid.toRows)
private def box18116_11_gram15_run0 : Option (Grid 12) := box18116_11_gram15_run0Rows.map Grid.ofRows
private theorem box18116_11_gram15_run0_eq : (box18116_11_gram14_left.bind (run row18116Orientation.signs 8 0x90416194913282769864926372636340)) = box18116_11_gram15_run0 := by decide +kernel

private theorem box18116_11_gram15_run : box18116_11_gram14_left.bind (run row18116Orientation.signs 8 0x90416194913282769864926372636340) = box18116_11_gram15_run0 :=
  box18116_11_gram15_run0_eq

private def box18116_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram15_run0 0 0 0 6 (125841580811764) false).map Grid.toRows)
private def box18116_11_gram15_left : Option (Grid 12) := box18116_11_gram15_leftRows.map Grid.ofRows
private theorem box18116_11_gram15_left_eq : splitChild? row18116Orientation.signs box18116_11_gram15_run0 0 0 0 6 (125841580811764) false = box18116_11_gram15_left := by decide +kernel

private def box18116_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_11_gram15_run0 0 0 0 6 (125841580811764) true).map Grid.toRows)
private def box18116_11_gram15_right : Option (Grid 12) := box18116_11_gram15_rightRows.map Grid.ofRows
private theorem box18116_11_gram15_right_eq : splitChild? row18116Orientation.signs box18116_11_gram15_run0 0 0 0 6 (125841580811764) true = box18116_11_gram15_right := by decide +kernel

private def box18116_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram15_left.bind (run row18116Orientation.signs 32 0x40a5a07470637043a052768154315321502174803240214074302130612042104286a2656384706321437043806276816390829074809840834032408310428661949263906380629132827180716390829072609263906370638062768163406120))).map Grid.toRows)
private def box18116_11_gram16_run0 : Option (Grid 12) := box18116_11_gram16_run0Rows.map Grid.ofRows
private theorem box18116_11_gram16_run0_eq : (box18116_11_gram15_left.bind (run row18116Orientation.signs 32 0x40a5a07470637043a052768154315321502174803240214074302130612042104286a2656384706321437043806276816390829074809840834032408310428661949263906380629132827180716390829072609263906370638062768163406120)) = box18116_11_gram16_run0 := by decide +kernel

private def box18116_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram16_run0.bind (run row18116Orientation.signs 17 0x40a5a07470637043a052768154315321502174803240214074302130612042104286))).map Grid.toRows)
private def box18116_11_gram16_run32 : Option (Grid 12) := box18116_11_gram16_run32Rows.map Grid.ofRows
private theorem box18116_11_gram16_run32_eq : (box18116_11_gram16_run0.bind (run row18116Orientation.signs 17 0x40a5a07470637043a052768154315321502174803240214074302130612042104286)) = box18116_11_gram16_run32 := by decide +kernel

private theorem box18116_11_gram16_run : box18116_11_gram15_left.bind (run row18116Orientation.signs 49 0x40a5a07470637043a052768154315321502174803240214074302130612042104286a2656384706321437043806276816390829074809840834032408310428661949263906380629132827180716390829072609263906370638062768163406120) = box18116_11_gram16_run32 :=
  run_from_eq row18116Orientation.signs 32 17 0x40a5a07470637043a052768154315321502174803240214074302130612042104286a2656384706321437043806276816390829074809840834032408310428661949263906380629132827180716390829072609263906370638062768163406120 box18116_11_gram16_run0_eq (box18116_11_gram16_run32_eq)

def box18116_11_gram16 : Tree 12 := .close 49 0x40a5a07470637043a052768154315321502174803240214074302130612042104286a2656384706321437043806276816390829074809840834032408310428661949263906380629132827180716390829072609263906370638062768163406120
private theorem box18116_11_gram16_checked : box18116_11_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box18116_11_gram16_run (by decide +kernel)

private def box18116_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram15_right.bind (run row18116Orientation.signs 32 0x605265715071713075ba70a8a054b5637563a743a0438062a352a05265328271807132405410a3b7b697b39742868276a265a065a7b497637463726370635062653263406320))).map Grid.toRows)
private def box18116_11_gram17_run0 : Option (Grid 12) := box18116_11_gram17_run0Rows.map Grid.ofRows
private theorem box18116_11_gram17_run0_eq : (box18116_11_gram15_right.bind (run row18116Orientation.signs 32 0x605265715071713075ba70a8a054b5637563a743a0438062a352a05265328271807132405410a3b7b697b39742868276a265a065a7b497637463726370635062653263406320)) = box18116_11_gram17_run0 := by decide +kernel

private def box18116_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram17_run0.bind (run row18116Orientation.signs 3 0x605265715071))).map Grid.toRows)
private def box18116_11_gram17_run32 : Option (Grid 12) := box18116_11_gram17_run32Rows.map Grid.ofRows
private theorem box18116_11_gram17_run32_eq : (box18116_11_gram17_run0.bind (run row18116Orientation.signs 3 0x605265715071)) = box18116_11_gram17_run32 := by decide +kernel

private theorem box18116_11_gram17_run : box18116_11_gram15_right.bind (run row18116Orientation.signs 35 0x605265715071713075ba70a8a054b5637563a743a0438062a352a05265328271807132405410a3b7b697b39742868276a265a065a7b497637463726370635062653263406320) = box18116_11_gram17_run32 :=
  run_from_eq row18116Orientation.signs 32 3 0x605265715071713075ba70a8a054b5637563a743a0438062a352a05265328271807132405410a3b7b697b39742868276a265a065a7b497637463726370635062653263406320 box18116_11_gram17_run0_eq (box18116_11_gram17_run32_eq)

def box18116_11_gram17 : Tree 12 := .close 35 0x605265715071713075ba70a8a054b5637563a743a0438062a352a05265328271807132405410a3b7b697b39742868276a265a065a7b497637463726370635062653263406320
private theorem box18116_11_gram17_checked : box18116_11_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram17_run (by decide +kernel)

def box18116_11_gram15 : Tree 12 := .split 8 0x90416194913282769864926372636340 0 6 (125841580811764) box18116_11_gram16 box18116_11_gram17
private theorem box18116_11_gram15_checked : box18116_11_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram15_run box18116_11_gram15_left_eq box18116_11_gram15_right_eq box18116_11_gram16_checked box18116_11_gram17_checked

private def box18116_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram14_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260))).map Grid.toRows)
private def box18116_11_gram18_run0 : Option (Grid 12) := box18116_11_gram18_run0Rows.map Grid.ofRows
private theorem box18116_11_gram18_run0_eq : (box18116_11_gram14_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260)) = box18116_11_gram18_run0 := by decide +kernel

private theorem box18116_11_gram18_run : box18116_11_gram14_right.bind (run row18116Orientation.signs 7 0x6420428682949264429698644260) = box18116_11_gram18_run0 :=
  box18116_11_gram18_run0_eq

def box18116_11_gram18 : Tree 12 := .close 7 0x6420428682949264429698644260
private theorem box18116_11_gram18_checked : box18116_11_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram18_run (by decide +kernel)

def box18116_11_gram14 : Tree 12 := .split 1 0x9263 4 6 (-168202989183111) box18116_11_gram15 box18116_11_gram18
private theorem box18116_11_gram14_checked : box18116_11_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram14_run box18116_11_gram14_left_eq box18116_11_gram14_right_eq box18116_11_gram15_checked box18116_11_gram18_checked

private def box18116_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram13_right.bind (run row18116Orientation.signs 16 0x312032a5a265a653653221505310a3b7b3976397b376a7b49763746350626320))).map Grid.toRows)
private def box18116_11_gram19_run0 : Option (Grid 12) := box18116_11_gram19_run0Rows.map Grid.ofRows
private theorem box18116_11_gram19_run0_eq : (box18116_11_gram13_right.bind (run row18116Orientation.signs 16 0x312032a5a265a653653221505310a3b7b3976397b376a7b49763746350626320)) = box18116_11_gram19_run0 := by decide +kernel

private theorem box18116_11_gram19_run : box18116_11_gram13_right.bind (run row18116Orientation.signs 16 0x312032a5a265a653653221505310a3b7b3976397b376a7b49763746350626320) = box18116_11_gram19_run0 :=
  box18116_11_gram19_run0_eq

def box18116_11_gram19 : Tree 12 := .close 16 0x312032a5a265a653653221505310a3b7b3976397b376a7b49763746350626320
private theorem box18116_11_gram19_checked : box18116_11_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram19_run (by decide +kernel)

def box18116_11_gram13 : Tree 12 := .split 0 0x0 0 6 (145910418618518) box18116_11_gram14 box18116_11_gram19
private theorem box18116_11_gram13_checked : box18116_11_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box18116_11_gram13_run box18116_11_gram13_left_eq box18116_11_gram13_right_eq box18116_11_gram14_checked box18116_11_gram19_checked

private def box18116_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_11_gram12_right.bind (run row18116Orientation.signs 18 0x716474939362615263426532423132406420639742969784986463549263746163416140))).map Grid.toRows)
private def box18116_11_gram20_run0 : Option (Grid 12) := box18116_11_gram20_run0Rows.map Grid.ofRows
private theorem box18116_11_gram20_run0_eq : (box18116_11_gram12_right.bind (run row18116Orientation.signs 18 0x716474939362615263426532423132406420639742969784986463549263746163416140)) = box18116_11_gram20_run0 := by decide +kernel

private theorem box18116_11_gram20_run : box18116_11_gram12_right.bind (run row18116Orientation.signs 18 0x716474939362615263426532423132406420639742969784986463549263746163416140) = box18116_11_gram20_run0 :=
  box18116_11_gram20_run0_eq

def box18116_11_gram20 : Tree 12 := .close 18 0x716474939362615263426532423132406420639742969784986463549263746163416140
private theorem box18116_11_gram20_checked : box18116_11_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box18116_11_gram20_run (by decide +kernel)

def box18116_11_gram12 : Tree 12 := .split 34 0x2130541042103210639797632153615260526532502121303210639797632153213032106397976321532130321063979763215321303210639797632153639063203210 4 6 (-128184864344514) box18116_11_gram13 box18116_11_gram20
private theorem box18116_11_gram12_checked : box18116_11_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_11_gram12_run box18116_11_gram12_left_eq box18116_11_gram12_right_eq box18116_11_gram13_checked box18116_11_gram20_checked

def box18116_11_gram0 : Tree 12 := .split 22 0x423121303210215321303210423021303210a39474932153904354a174818371325180417531723021303210 0 6 (105772743005010) box18116_11_gram1 box18116_11_gram12
private theorem box18116_11_gram0_checked : box18116_11_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_11_start = true :=
  Tree.checkToFrom_split_eq box18116_11_gram0_run box18116_11_gram0_left_eq box18116_11_gram0_right_eq box18116_11_gram1_checked box18116_11_gram12_checked

def box18116_11 : CoherenceTree 12 := .box box18116_11_gram0

theorem box18116_11_checked : box18116_11.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box18116_11_gram0)
    box18116_11_start_eq box18116_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
