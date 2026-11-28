module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13228_0_start : Option (Grid 12) := box13228_0_startRows.map Grid.ofRows
private theorem box13228_0_start_eq : (some (angleStart row13228Pattern row13228Cuts (203787883138514, 204157319045446))) = box13228_0_start := by decide +kernel

private def box13228_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_start.bind (run row13228Orientation.signs 7 0xa1b451b4b174b041b1a7a9b697b4))).map Grid.toRows)
private def box13228_0_gram0_run0 : Option (Grid 12) := box13228_0_gram0_run0Rows.map Grid.ofRows
private theorem box13228_0_gram0_run0_eq : (box13228_0_start.bind (run row13228Orientation.signs 7 0xa1b451b4b174b041b1a7a9b697b4)) = box13228_0_gram0_run0 := by decide +kernel

private theorem box13228_0_gram0_run : box13228_0_start.bind (run row13228Orientation.signs 7 0xa1b451b4b174b041b1a7a9b697b4) = box13228_0_gram0_run0 :=
  box13228_0_gram0_run0_eq

private def box13228_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_run0 0 0 4 8 (108883598559678) false).map Grid.toRows)
private def box13228_0_gram0_left : Option (Grid 12) := box13228_0_gram0_leftRows.map Grid.ofRows
private theorem box13228_0_gram0_left_eq : splitChild? row13228Orientation.signs box13228_0_gram0_run0 0 0 4 8 (108883598559678) false = box13228_0_gram0_left := by decide +kernel

private def box13228_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_run0 0 0 4 8 (108883598559678) true).map Grid.toRows)
private def box13228_0_gram0_right : Option (Grid 12) := box13228_0_gram0_rightRows.map Grid.ofRows
private theorem box13228_0_gram0_right_eq : splitChild? row13228Orientation.signs box13228_0_gram0_run0 0 0 4 8 (108883598559678) true = box13228_0_gram0_right := by decide +kernel

private theorem box13228_0_gram1_run : box13228_0_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_0_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_0_gram0_left

private def box13228_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_left 0 0 3 4 (97323601729314) false).map Grid.toRows)
private def box13228_0_gram1_left : Option (Grid 12) := box13228_0_gram1_leftRows.map Grid.ofRows
private theorem box13228_0_gram1_left_eq : splitChild? row13228Orientation.signs box13228_0_gram0_left 0 0 3 4 (97323601729314) false = box13228_0_gram1_left := by decide +kernel

private def box13228_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_left 0 0 3 4 (97323601729314) true).map Grid.toRows)
private def box13228_0_gram1_right : Option (Grid 12) := box13228_0_gram1_rightRows.map Grid.ofRows
private theorem box13228_0_gram1_right_eq : splitChild? row13228Orientation.signs box13228_0_gram0_left 0 0 3 4 (97323601729314) true = box13228_0_gram1_right := by decide +kernel

private def box13228_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram1_left.bind (run row13228Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13228_0_gram2_run0 : Option (Grid 12) := box13228_0_gram2_run0Rows.map Grid.ofRows
private theorem box13228_0_gram2_run0_eq : (box13228_0_gram1_left.bind (run row13228Orientation.signs 1 0x4031)) = box13228_0_gram2_run0 := by decide +kernel

private theorem box13228_0_gram2_run : box13228_0_gram1_left.bind (run row13228Orientation.signs 1 0x4031) = box13228_0_gram2_run0 :=
  box13228_0_gram2_run0_eq

private def box13228_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram2_run0 0 0 4 8 (61246738316794) false).map Grid.toRows)
private def box13228_0_gram2_left : Option (Grid 12) := box13228_0_gram2_leftRows.map Grid.ofRows
private theorem box13228_0_gram2_left_eq : splitChild? row13228Orientation.signs box13228_0_gram2_run0 0 0 4 8 (61246738316794) false = box13228_0_gram2_left := by decide +kernel

private def box13228_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram2_run0 0 0 4 8 (61246738316794) true).map Grid.toRows)
private def box13228_0_gram2_right : Option (Grid 12) := box13228_0_gram2_rightRows.map Grid.ofRows
private theorem box13228_0_gram2_right_eq : splitChild? row13228Orientation.signs box13228_0_gram2_run0 0 0 4 8 (61246738316794) true = box13228_0_gram2_right := by decide +kernel

private def box13228_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram2_left.bind (run row13228Orientation.signs 4 0xb041b07440737084))).map Grid.toRows)
private def box13228_0_gram3_run0 : Option (Grid 12) := box13228_0_gram3_run0Rows.map Grid.ofRows
private theorem box13228_0_gram3_run0_eq : (box13228_0_gram2_left.bind (run row13228Orientation.signs 4 0xb041b07440737084)) = box13228_0_gram3_run0 := by decide +kernel

private theorem box13228_0_gram3_run : box13228_0_gram2_left.bind (run row13228Orientation.signs 4 0xb041b07440737084) = box13228_0_gram3_run0 :=
  box13228_0_gram3_run0_eq

def box13228_0_gram3 : Tree 12 := .close 4 0xb041b07440737084
private theorem box13228_0_gram3_checked : box13228_0_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box13228_0_gram3_run (by decide +kernel)

private def box13228_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143))).map Grid.toRows)
private def box13228_0_gram4_run0 : Option (Grid 12) := box13228_0_gram4_run0Rows.map Grid.ofRows
private theorem box13228_0_gram4_run0_eq : (box13228_0_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143)) = box13228_0_gram4_run0 := by decide +kernel

private theorem box13228_0_gram4_run : box13228_0_gram2_right.bind (run row13228Orientation.signs 4 0x874181a5a8948143) = box13228_0_gram4_run0 :=
  box13228_0_gram4_run0_eq

private def box13228_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram4_run0 0 0 3 4 (55466739901612) false).map Grid.toRows)
private def box13228_0_gram4_left : Option (Grid 12) := box13228_0_gram4_leftRows.map Grid.ofRows
private theorem box13228_0_gram4_left_eq : splitChild? row13228Orientation.signs box13228_0_gram4_run0 0 0 3 4 (55466739901612) false = box13228_0_gram4_left := by decide +kernel

private def box13228_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram4_run0 0 0 3 4 (55466739901612) true).map Grid.toRows)
private def box13228_0_gram4_right : Option (Grid 12) := box13228_0_gram4_rightRows.map Grid.ofRows
private theorem box13228_0_gram4_right_eq : splitChild? row13228Orientation.signs box13228_0_gram4_run0 0 0 3 4 (55466739901612) true = box13228_0_gram4_right := by decide +kernel

private def box13228_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram4_left.bind (run row13228Orientation.signs 2 0x84738743))).map Grid.toRows)
private def box13228_0_gram5_run0 : Option (Grid 12) := box13228_0_gram5_run0Rows.map Grid.ofRows
private theorem box13228_0_gram5_run0_eq : (box13228_0_gram4_left.bind (run row13228Orientation.signs 2 0x84738743)) = box13228_0_gram5_run0 := by decide +kernel

private theorem box13228_0_gram5_run : box13228_0_gram4_left.bind (run row13228Orientation.signs 2 0x84738743) = box13228_0_gram5_run0 :=
  box13228_0_gram5_run0_eq

def box13228_0_gram5 : Tree 12 := .close 2 0x84738743
private theorem box13228_0_gram5_checked : box13228_0_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box13228_0_gram5_run (by decide +kernel)

private def box13228_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram4_right.bind (run row13228Orientation.signs 3 0x807470434031))).map Grid.toRows)
private def box13228_0_gram6_run0 : Option (Grid 12) := box13228_0_gram6_run0Rows.map Grid.ofRows
private theorem box13228_0_gram6_run0_eq : (box13228_0_gram4_right.bind (run row13228Orientation.signs 3 0x807470434031)) = box13228_0_gram6_run0 := by decide +kernel

private theorem box13228_0_gram6_run : box13228_0_gram4_right.bind (run row13228Orientation.signs 3 0x807470434031) = box13228_0_gram6_run0 :=
  box13228_0_gram6_run0_eq

def box13228_0_gram6 : Tree 12 := .close 3 0x807470434031
private theorem box13228_0_gram6_checked : box13228_0_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box13228_0_gram6_run (by decide +kernel)

def box13228_0_gram4 : Tree 12 := .split 4 0x874181a5a8948143 3 4 (55466739901612) box13228_0_gram5 box13228_0_gram6
private theorem box13228_0_gram4_checked : box13228_0_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_0_gram4_run box13228_0_gram4_left_eq box13228_0_gram4_right_eq box13228_0_gram5_checked box13228_0_gram6_checked

def box13228_0_gram2 : Tree 12 := .split 1 0x4031 4 8 (61246738316794) box13228_0_gram3 box13228_0_gram4
private theorem box13228_0_gram2_checked : box13228_0_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_0_gram2_run box13228_0_gram2_left_eq box13228_0_gram2_right_eq box13228_0_gram3_checked box13228_0_gram4_checked

private def box13228_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram1_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_0_gram7_run0 : Option (Grid 12) := box13228_0_gram7_run0Rows.map Grid.ofRows
private theorem box13228_0_gram7_run0_eq : (box13228_0_gram1_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_0_gram7_run0 := by decide +kernel

private theorem box13228_0_gram7_run : box13228_0_gram1_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_0_gram7_run0 :=
  box13228_0_gram7_run0_eq

def box13228_0_gram7 : Tree 12 := .close 1 0x3041
private theorem box13228_0_gram7_checked : box13228_0_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_0_gram7_run (by decide +kernel)

def box13228_0_gram1 : Tree 12 := .split 0 0x0 3 4 (97323601729314) box13228_0_gram2 box13228_0_gram7
private theorem box13228_0_gram1_checked : box13228_0_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_0_gram1_run box13228_0_gram1_left_eq box13228_0_gram1_right_eq box13228_0_gram2_checked box13228_0_gram7_checked

private theorem box13228_0_gram8_run : box13228_0_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_0_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_0_gram0_right

private def box13228_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_right 0 0 3 4 (97323601729314) false).map Grid.toRows)
private def box13228_0_gram8_left : Option (Grid 12) := box13228_0_gram8_leftRows.map Grid.ofRows
private theorem box13228_0_gram8_left_eq : splitChild? row13228Orientation.signs box13228_0_gram0_right 0 0 3 4 (97323601729314) false = box13228_0_gram8_left := by decide +kernel

private def box13228_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram0_right 0 0 3 4 (97323601729314) true).map Grid.toRows)
private def box13228_0_gram8_right : Option (Grid 12) := box13228_0_gram8_rightRows.map Grid.ofRows
private theorem box13228_0_gram8_right_eq : splitChild? row13228Orientation.signs box13228_0_gram0_right 0 0 3 4 (97323601729314) true = box13228_0_gram8_right := by decide +kernel

private def box13228_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram8_left.bind (run row13228Orientation.signs 2 0xa3b7b341))).map Grid.toRows)
private def box13228_0_gram9_run0 : Option (Grid 12) := box13228_0_gram9_run0Rows.map Grid.ofRows
private theorem box13228_0_gram9_run0_eq : (box13228_0_gram8_left.bind (run row13228Orientation.signs 2 0xa3b7b341)) = box13228_0_gram9_run0 := by decide +kernel

private theorem box13228_0_gram9_run : box13228_0_gram8_left.bind (run row13228Orientation.signs 2 0xa3b7b341) = box13228_0_gram9_run0 :=
  box13228_0_gram9_run0_eq

private def box13228_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram9_run0 0 0 4 8 (156520458802562) false).map Grid.toRows)
private def box13228_0_gram9_left : Option (Grid 12) := box13228_0_gram9_leftRows.map Grid.ofRows
private theorem box13228_0_gram9_left_eq : splitChild? row13228Orientation.signs box13228_0_gram9_run0 0 0 4 8 (156520458802562) false = box13228_0_gram9_left := by decide +kernel

private def box13228_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram9_run0 0 0 4 8 (156520458802562) true).map Grid.toRows)
private def box13228_0_gram9_right : Option (Grid 12) := box13228_0_gram9_rightRows.map Grid.ofRows
private theorem box13228_0_gram9_right_eq : splitChild? row13228Orientation.signs box13228_0_gram9_run0 0 0 4 8 (156520458802562) true = box13228_0_gram9_right := by decide +kernel

private theorem box13228_0_gram10_run : box13228_0_gram9_left.bind (run row13228Orientation.signs 0 0x0) = box13228_0_gram9_left :=
  run_from_zero row13228Orientation.signs 0 box13228_0_gram9_left

private def box13228_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram9_left 0 0 3 4 (55466739901612) false).map Grid.toRows)
private def box13228_0_gram10_left : Option (Grid 12) := box13228_0_gram10_leftRows.map Grid.ofRows
private theorem box13228_0_gram10_left_eq : splitChild? row13228Orientation.signs box13228_0_gram9_left 0 0 3 4 (55466739901612) false = box13228_0_gram10_left := by decide +kernel

private def box13228_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_0_gram9_left 0 0 3 4 (55466739901612) true).map Grid.toRows)
private def box13228_0_gram10_right : Option (Grid 12) := box13228_0_gram10_rightRows.map Grid.ofRows
private theorem box13228_0_gram10_right_eq : splitChild? row13228Orientation.signs box13228_0_gram9_left 0 0 3 4 (55466739901612) true = box13228_0_gram10_right := by decide +kernel

private def box13228_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram10_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341))).map Grid.toRows)
private def box13228_0_gram11_run0 : Option (Grid 12) := box13228_0_gram11_run0Rows.map Grid.ofRows
private theorem box13228_0_gram11_run0_eq : (box13228_0_gram10_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341)) = box13228_0_gram11_run0 := by decide +kernel

private theorem box13228_0_gram11_run : box13228_0_gram10_left.bind (run row13228Orientation.signs 3 0xb3a4a374b341) = box13228_0_gram11_run0 :=
  box13228_0_gram11_run0_eq

def box13228_0_gram11 : Tree 12 := .close 3 0xb3a4a374b341
private theorem box13228_0_gram11_checked : box13228_0_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box13228_0_gram11_run (by decide +kernel)

private def box13228_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram10_right.bind (run row13228Orientation.signs 7 0xba4343baa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_0_gram12_run0 : Option (Grid 12) := box13228_0_gram12_run0Rows.map Grid.ofRows
private theorem box13228_0_gram12_run0_eq : (box13228_0_gram10_right.bind (run row13228Orientation.signs 7 0xba4343baa3b7b3a7a3b4b374b341)) = box13228_0_gram12_run0 := by decide +kernel

private theorem box13228_0_gram12_run : box13228_0_gram10_right.bind (run row13228Orientation.signs 7 0xba4343baa3b7b3a7a3b4b374b341) = box13228_0_gram12_run0 :=
  box13228_0_gram12_run0_eq

def box13228_0_gram12 : Tree 12 := .close 7 0xba4343baa3b7b3a7a3b4b374b341
private theorem box13228_0_gram12_checked : box13228_0_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_0_gram12_run (by decide +kernel)

def box13228_0_gram10 : Tree 12 := .split 0 0x0 3 4 (55466739901612) box13228_0_gram11 box13228_0_gram12
private theorem box13228_0_gram10_checked : box13228_0_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box13228_0_gram10_run box13228_0_gram10_left_eq box13228_0_gram10_right_eq box13228_0_gram11_checked box13228_0_gram12_checked

private def box13228_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram9_right.bind (run row13228Orientation.signs 32 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7b3a75486a894a394a074a854a9b397437043a031b31070b965b893b860b86498a3b7b08693849084b074a054b341a0419041403186b954984398b89491848143))).map Grid.toRows)
private def box13228_0_gram13_run0 : Option (Grid 12) := box13228_0_gram13_run0Rows.map Grid.ofRows
private theorem box13228_0_gram13_run0_eq : (box13228_0_gram9_right.bind (run row13228Orientation.signs 32 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7b3a75486a894a394a074a854a9b397437043a031b31070b965b893b860b86498a3b7b08693849084b074a054b341a0419041403186b954984398b89491848143)) = box13228_0_gram13_run0 := by decide +kernel

private def box13228_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram13_run0.bind (run row13228Orientation.signs 14 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7))).map Grid.toRows)
private def box13228_0_gram13_run32 : Option (Grid 12) := box13228_0_gram13_run32Rows.map Grid.ofRows
private theorem box13228_0_gram13_run32_eq : (box13228_0_gram13_run0.bind (run row13228Orientation.signs 14 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7)) = box13228_0_gram13_run32 := by decide +kernel

private theorem box13228_0_gram13_run : box13228_0_gram9_right.bind (run row13228Orientation.signs 46 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7b3a75486a894a394a074a854a9b397437043a031b31070b965b893b860b86498a3b7b08693849084b074a054b341a0419041403186b954984398b89491848143) = box13228_0_gram13_run32 :=
  run_from_eq row13228Orientation.signs 32 14 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7b3a75486a894a394a074a854a9b397437043a031b31070b965b893b860b86498a3b7b08693849084b074a054b341a0419041403186b954984398b89491848143 box13228_0_gram13_run0_eq (box13228_0_gram13_run32_eq)

def box13228_0_gram13 : Tree 12 := .close 46 0x409890a680a6a894a974a074a854a9b370434071a03193b860a8a3b7b3a75486a894a394a074a854a9b397437043a031b31070b965b893b860b86498a3b7b08693849084b074a054b341a0419041403186b954984398b89491848143
private theorem box13228_0_gram13_checked : box13228_0_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box13228_0_gram13_run (by decide +kernel)

def box13228_0_gram9 : Tree 12 := .split 2 0xa3b7b341 4 8 (156520458802562) box13228_0_gram10 box13228_0_gram13
private theorem box13228_0_gram9_checked : box13228_0_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box13228_0_gram9_run box13228_0_gram9_left_eq box13228_0_gram9_right_eq box13228_0_gram10_checked box13228_0_gram13_checked

private def box13228_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_0_gram8_right.bind (run row13228Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13228_0_gram14_run0 : Option (Grid 12) := box13228_0_gram14_run0Rows.map Grid.ofRows
private theorem box13228_0_gram14_run0_eq : (box13228_0_gram8_right.bind (run row13228Orientation.signs 1 0x3041)) = box13228_0_gram14_run0 := by decide +kernel

private theorem box13228_0_gram14_run : box13228_0_gram8_right.bind (run row13228Orientation.signs 1 0x3041) = box13228_0_gram14_run0 :=
  box13228_0_gram14_run0_eq

def box13228_0_gram14 : Tree 12 := .close 1 0x3041
private theorem box13228_0_gram14_checked : box13228_0_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box13228_0_gram14_run (by decide +kernel)

def box13228_0_gram8 : Tree 12 := .split 0 0x0 3 4 (97323601729314) box13228_0_gram9 box13228_0_gram14
private theorem box13228_0_gram8_checked : box13228_0_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_0_gram8_run box13228_0_gram8_left_eq box13228_0_gram8_right_eq box13228_0_gram9_checked box13228_0_gram14_checked

def box13228_0_gram0 : Tree 12 := .split 7 0xa1b451b4b174b041b1a7a9b697b4 4 8 (108883598559678) box13228_0_gram1 box13228_0_gram8
private theorem box13228_0_gram0_checked : box13228_0_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_0_start = true :=
  Tree.checkToFrom_split_eq box13228_0_gram0_run box13228_0_gram0_left_eq box13228_0_gram0_right_eq box13228_0_gram1_checked box13228_0_gram8_checked

def box13228_0 : CoherenceTree 12 := .box box13228_0_gram0

theorem box13228_0_checked : box13228_0.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13228_0_gram0)
    box13228_0_start_eq box13228_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
