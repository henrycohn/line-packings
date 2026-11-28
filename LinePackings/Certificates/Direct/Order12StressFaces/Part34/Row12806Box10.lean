module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12806_10_start : Option (Grid 12) := box12806_10_startRows.map Grid.ofRows
private theorem box12806_10_start_eq : (some (angleStart row12806Pattern row12806Cuts (207482242207841, 207851678114774))) = box12806_10_start := by decide +kernel

private def box12806_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_start.bind (run row12806Orientation.signs 10 0x321021303210213032102130321021304295b1a4))).map Grid.toRows)
private def box12806_10_gram0_run0 : Option (Grid 12) := box12806_10_gram0_run0Rows.map Grid.ofRows
private theorem box12806_10_gram0_run0_eq : (box12806_10_start.bind (run row12806Orientation.signs 10 0x321021303210213032102130321021304295b1a4)) = box12806_10_gram0_run0 := by decide +kernel

private theorem box12806_10_gram0_run : box12806_10_start.bind (run row12806Orientation.signs 10 0x321021303210213032102130321021304295b1a4) = box12806_10_gram0_run0 :=
  box12806_10_gram0_run0_eq

private def box12806_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
private def box12806_10_gram0_left : Option (Grid 12) := box12806_10_gram0_leftRows.map Grid.ofRows
private theorem box12806_10_gram0_left_eq : splitChild? row12806Orientation.signs box12806_10_gram0_run0 0 0 3 11 (-116128698489512) false = box12806_10_gram0_left := by decide +kernel

private def box12806_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
private def box12806_10_gram0_right : Option (Grid 12) := box12806_10_gram0_rightRows.map Grid.ofRows
private theorem box12806_10_gram0_right_eq : splitChild? row12806Orientation.signs box12806_10_gram0_run0 0 0 3 11 (-116128698489512) true = box12806_10_gram0_right := by decide +kernel

private theorem box12806_10_gram1_run : box12806_10_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram0_left

private def box12806_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram0_left 0 0 3 4 (113523452323222) false).map Grid.toRows)
private def box12806_10_gram1_left : Option (Grid 12) := box12806_10_gram1_leftRows.map Grid.ofRows
private theorem box12806_10_gram1_left_eq : splitChild? row12806Orientation.signs box12806_10_gram0_left 0 0 3 4 (113523452323222) false = box12806_10_gram1_left := by decide +kernel

private def box12806_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram0_left 0 0 3 4 (113523452323222) true).map Grid.toRows)
private def box12806_10_gram1_right : Option (Grid 12) := box12806_10_gram1_rightRows.map Grid.ofRows
private theorem box12806_10_gram1_right_eq : splitChild? row12806Orientation.signs box12806_10_gram0_left 0 0 3 4 (113523452323222) true = box12806_10_gram1_right := by decide +kernel

private theorem box12806_10_gram2_run : box12806_10_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram1_left

private def box12806_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram1_left 0 0 3 11 (-161990188302143) false).map Grid.toRows)
private def box12806_10_gram2_left : Option (Grid 12) := box12806_10_gram2_leftRows.map Grid.ofRows
private theorem box12806_10_gram2_left_eq : splitChild? row12806Orientation.signs box12806_10_gram1_left 0 0 3 11 (-161990188302143) false = box12806_10_gram2_left := by decide +kernel

private def box12806_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram1_left 0 0 3 11 (-161990188302143) true).map Grid.toRows)
private def box12806_10_gram2_right : Option (Grid 12) := box12806_10_gram2_rightRows.map Grid.ofRows
private theorem box12806_10_gram2_right_eq : splitChild? row12806Orientation.signs box12806_10_gram1_left 0 0 3 11 (-161990188302143) true = box12806_10_gram2_right := by decide +kernel

private theorem box12806_10_gram3_run : box12806_10_gram2_left.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram2_left :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram2_left

private def box12806_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram2_left 0 0 3 4 (68964585593736) false).map Grid.toRows)
private def box12806_10_gram3_left : Option (Grid 12) := box12806_10_gram3_leftRows.map Grid.ofRows
private theorem box12806_10_gram3_left_eq : splitChild? row12806Orientation.signs box12806_10_gram2_left 0 0 3 4 (68964585593736) false = box12806_10_gram3_left := by decide +kernel

private def box12806_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram2_left 0 0 3 4 (68964585593736) true).map Grid.toRows)
private def box12806_10_gram3_right : Option (Grid 12) := box12806_10_gram3_rightRows.map Grid.ofRows
private theorem box12806_10_gram3_right_eq : splitChild? row12806Orientation.signs box12806_10_gram2_left 0 0 3 4 (68964585593736) true = box12806_10_gram3_right := by decide +kernel

private theorem box12806_10_gram4_run : box12806_10_gram3_left.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram3_left :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram3_left

private def box12806_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram3_left 0 0 3 11 (-184920933208459) false).map Grid.toRows)
private def box12806_10_gram4_left : Option (Grid 12) := box12806_10_gram4_leftRows.map Grid.ofRows
private theorem box12806_10_gram4_left_eq : splitChild? row12806Orientation.signs box12806_10_gram3_left 0 0 3 11 (-184920933208459) false = box12806_10_gram4_left := by decide +kernel

private def box12806_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram3_left 0 0 3 11 (-184920933208459) true).map Grid.toRows)
private def box12806_10_gram4_right : Option (Grid 12) := box12806_10_gram4_rightRows.map Grid.ofRows
private theorem box12806_10_gram4_right_eq : splitChild? row12806Orientation.signs box12806_10_gram3_left 0 0 3 11 (-184920933208459) true = box12806_10_gram4_right := by decide +kernel

private def box12806_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram4_left.bind (run row12806Orientation.signs 8 0x51bab183817374ba74b587b384b3b783))).map Grid.toRows)
private def box12806_10_gram5_run0 : Option (Grid 12) := box12806_10_gram5_run0Rows.map Grid.ofRows
private theorem box12806_10_gram5_run0_eq : (box12806_10_gram4_left.bind (run row12806Orientation.signs 8 0x51bab183817374ba74b587b384b3b783)) = box12806_10_gram5_run0 := by decide +kernel

private theorem box12806_10_gram5_run : box12806_10_gram4_left.bind (run row12806Orientation.signs 8 0x51bab183817374ba74b587b384b3b783) = box12806_10_gram5_run0 :=
  box12806_10_gram5_run0_eq

private def box12806_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram5_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box12806_10_gram5_left : Option (Grid 12) := box12806_10_gram5_leftRows.map Grid.ofRows
private theorem box12806_10_gram5_left_eq : splitChild? row12806Orientation.signs box12806_10_gram5_run0 0 0 3 4 (46685152228993) false = box12806_10_gram5_left := by decide +kernel

private def box12806_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram5_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box12806_10_gram5_right : Option (Grid 12) := box12806_10_gram5_rightRows.map Grid.ofRows
private theorem box12806_10_gram5_right_eq : splitChild? row12806Orientation.signs box12806_10_gram5_run0 0 0 3 4 (46685152228993) true = box12806_10_gram5_right := by decide +kernel

private def box12806_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram5_left.bind (run row12806Orientation.signs 17 0x81b7b187b17575b45174715487b381b3b17374b1b74174ba51b4b174b183b7438143))).map Grid.toRows)
private def box12806_10_gram6_run0 : Option (Grid 12) := box12806_10_gram6_run0Rows.map Grid.ofRows
private theorem box12806_10_gram6_run0_eq : (box12806_10_gram5_left.bind (run row12806Orientation.signs 17 0x81b7b187b17575b45174715487b381b3b17374b1b74174ba51b4b174b183b7438143)) = box12806_10_gram6_run0 := by decide +kernel

private theorem box12806_10_gram6_run : box12806_10_gram5_left.bind (run row12806Orientation.signs 17 0x81b7b187b17575b45174715487b381b3b17374b1b74174ba51b4b174b183b7438143) = box12806_10_gram6_run0 :=
  box12806_10_gram6_run0_eq

def box12806_10_gram6 : Tree 12 := .close 17 0x81b7b187b17575b45174715487b381b3b17374b1b74174ba51b4b174b183b7438143
private theorem box12806_10_gram6_checked : box12806_10_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_10_gram6_run (by decide +kernel)

private def box12806_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031))).map Grid.toRows)
private def box12806_10_gram7_run0 : Option (Grid 12) := box12806_10_gram7_run0Rows.map Grid.ofRows
private theorem box12806_10_gram7_run0_eq : (box12806_10_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031)) = box12806_10_gram7_run0 := by decide +kernel

private theorem box12806_10_gram7_run : box12806_10_gram5_right.bind (run row12806Orientation.signs 5 0x7043432070b4b0434031) = box12806_10_gram7_run0 :=
  box12806_10_gram7_run0_eq

def box12806_10_gram7 : Tree 12 := .close 5 0x7043432070b4b0434031
private theorem box12806_10_gram7_checked : box12806_10_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram7_run (by decide +kernel)

def box12806_10_gram5 : Tree 12 := .split 8 0x51bab183817374ba74b587b384b3b783 3 4 (46685152228993) box12806_10_gram6 box12806_10_gram7
private theorem box12806_10_gram5_checked : box12806_10_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram5_run box12806_10_gram5_left_eq box12806_10_gram5_right_eq box12806_10_gram6_checked box12806_10_gram7_checked

private def box12806_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram4_right.bind (run row12806Orientation.signs 9 0x51bab183814353ba93b8a3b453b484b3b783))).map Grid.toRows)
private def box12806_10_gram8_run0 : Option (Grid 12) := box12806_10_gram8_run0Rows.map Grid.ofRows
private theorem box12806_10_gram8_run0_eq : (box12806_10_gram4_right.bind (run row12806Orientation.signs 9 0x51bab183814353ba93b8a3b453b484b3b783)) = box12806_10_gram8_run0 := by decide +kernel

private theorem box12806_10_gram8_run : box12806_10_gram4_right.bind (run row12806Orientation.signs 9 0x51bab183814353ba93b8a3b453b484b3b783) = box12806_10_gram8_run0 :=
  box12806_10_gram8_run0_eq

private def box12806_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram8_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box12806_10_gram8_left : Option (Grid 12) := box12806_10_gram8_leftRows.map Grid.ofRows
private theorem box12806_10_gram8_left_eq : splitChild? row12806Orientation.signs box12806_10_gram8_run0 0 0 3 4 (46685152228993) false = box12806_10_gram8_left := by decide +kernel

private def box12806_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram8_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box12806_10_gram8_right : Option (Grid 12) := box12806_10_gram8_rightRows.map Grid.ofRows
private theorem box12806_10_gram8_right_eq : splitChild? row12806Orientation.signs box12806_10_gram8_run0 0 0 3 4 (46685152228993) true = box12806_10_gram8_right := by decide +kernel

private def box12806_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram8_left.bind (run row12806Orientation.signs 32 0xb398b97593759765975395436532324075ba93b8b9859375637597654253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b1736592b7a1b2a142baa154b2a163a785b4a3b453b451b4a354b183b14381434031))).map Grid.toRows)
private def box12806_10_gram9_run0 : Option (Grid 12) := box12806_10_gram9_run0Rows.map Grid.ofRows
private theorem box12806_10_gram9_run0_eq : (box12806_10_gram8_left.bind (run row12806Orientation.signs 32 0xb398b97593759765975395436532324075ba93b8b9859375637597654253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b1736592b7a1b2a142baa154b2a163a785b4a3b453b451b4a354b183b14381434031)) = box12806_10_gram9_run0 := by decide +kernel

private def box12806_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram9_run0.bind (run row12806Orientation.signs 15 0xb398b97593759765975395436532324075ba93b8b9859375637597654253))).map Grid.toRows)
private def box12806_10_gram9_run32 : Option (Grid 12) := box12806_10_gram9_run32Rows.map Grid.ofRows
private theorem box12806_10_gram9_run32_eq : (box12806_10_gram9_run0.bind (run row12806Orientation.signs 15 0xb398b97593759765975395436532324075ba93b8b9859375637597654253)) = box12806_10_gram9_run32 := by decide +kernel

private theorem box12806_10_gram9_run : box12806_10_gram8_left.bind (run row12806Orientation.signs 47 0xb398b97593759765975395436532324075ba93b8b9859375637597654253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b1736592b7a1b2a142baa154b2a163a785b4a3b453b451b4a354b183b14381434031) = box12806_10_gram9_run32 :=
  run_from_eq row12806Orientation.signs 32 15 0xb398b97593759765975395436532324075ba93b8b9859375637597654253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b1736592b7a1b2a142baa154b2a163a785b4a3b453b451b4a354b183b14381434031 box12806_10_gram9_run0_eq (box12806_10_gram9_run32_eq)

def box12806_10_gram9 : Tree 12 := .close 47 0xb398b97593759765975395436532324075ba93b8b9859375637597654253b9436532b7a1324093856375a15442536532324075ba85b742b551b487b3b1736592b7a1b2a142baa154b2a163a785b4a3b453b451b4a354b183b14381434031
private theorem box12806_10_gram9_checked : box12806_10_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box12806_10_gram9_run (by decide +kernel)

private def box12806_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_10_gram10_run0 : Option (Grid 12) := box12806_10_gram10_run0Rows.map Grid.ofRows
private theorem box12806_10_gram10_run0_eq : (box12806_10_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_10_gram10_run0 := by decide +kernel

private theorem box12806_10_gram10_run : box12806_10_gram8_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_10_gram10_run0 :=
  box12806_10_gram10_run0_eq

def box12806_10_gram10 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_10_gram10_checked : box12806_10_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram10_run (by decide +kernel)

def box12806_10_gram8 : Tree 12 := .split 9 0x51bab183814353ba93b8a3b453b484b3b783 3 4 (46685152228993) box12806_10_gram9 box12806_10_gram10
private theorem box12806_10_gram8_checked : box12806_10_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12806_10_gram8_run box12806_10_gram8_left_eq box12806_10_gram8_right_eq box12806_10_gram9_checked box12806_10_gram10_checked

def box12806_10_gram4 : Tree 12 := .split 0 0x0 3 11 (-184920933208459) box12806_10_gram5 box12806_10_gram8
private theorem box12806_10_gram4_checked : box12806_10_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram4_run box12806_10_gram4_left_eq box12806_10_gram4_right_eq box12806_10_gram5_checked box12806_10_gram8_checked

private def box12806_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram3_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_10_gram11_run0 : Option (Grid 12) := box12806_10_gram11_run0Rows.map Grid.ofRows
private theorem box12806_10_gram11_run0_eq : (box12806_10_gram3_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_10_gram11_run0 := by decide +kernel

private theorem box12806_10_gram11_run : box12806_10_gram3_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_10_gram11_run0 :=
  box12806_10_gram11_run0_eq

def box12806_10_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12806_10_gram11_checked : box12806_10_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram11_run (by decide +kernel)

def box12806_10_gram3 : Tree 12 := .split 0 0x0 3 4 (68964585593736) box12806_10_gram4 box12806_10_gram11
private theorem box12806_10_gram3_checked : box12806_10_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram3_run box12806_10_gram3_left_eq box12806_10_gram3_right_eq box12806_10_gram4_checked box12806_10_gram11_checked

private theorem box12806_10_gram12_run : box12806_10_gram2_right.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram2_right :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram2_right

private def box12806_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram2_right 0 0 3 4 (68964585593736) false).map Grid.toRows)
private def box12806_10_gram12_left : Option (Grid 12) := box12806_10_gram12_leftRows.map Grid.ofRows
private theorem box12806_10_gram12_left_eq : splitChild? row12806Orientation.signs box12806_10_gram2_right 0 0 3 4 (68964585593736) false = box12806_10_gram12_left := by decide +kernel

private def box12806_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram2_right 0 0 3 4 (68964585593736) true).map Grid.toRows)
private def box12806_10_gram12_right : Option (Grid 12) := box12806_10_gram12_rightRows.map Grid.ofRows
private theorem box12806_10_gram12_right_eq : splitChild? row12806Orientation.signs box12806_10_gram2_right 0 0 3 4 (68964585593736) true = box12806_10_gram12_right := by decide +kernel

private def box12806_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031))).map Grid.toRows)
private def box12806_10_gram13_run0 : Option (Grid 12) := box12806_10_gram13_run0Rows.map Grid.ofRows
private theorem box12806_10_gram13_run0_eq : (box12806_10_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031)) = box12806_10_gram13_run0 := by decide +kernel

private theorem box12806_10_gram13_run : box12806_10_gram12_left.bind (run row12806Orientation.signs 5 0x814353baa3b484b34031) = box12806_10_gram13_run0 :=
  box12806_10_gram13_run0_eq

private def box12806_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram13_run0 0 0 3 11 (-139059443395828) false).map Grid.toRows)
private def box12806_10_gram13_left : Option (Grid 12) := box12806_10_gram13_leftRows.map Grid.ofRows
private theorem box12806_10_gram13_left_eq : splitChild? row12806Orientation.signs box12806_10_gram13_run0 0 0 3 11 (-139059443395828) false = box12806_10_gram13_left := by decide +kernel

private def box12806_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram13_run0 0 0 3 11 (-139059443395828) true).map Grid.toRows)
private def box12806_10_gram13_right : Option (Grid 12) := box12806_10_gram13_rightRows.map Grid.ofRows
private theorem box12806_10_gram13_right_eq : splitChild? row12806Orientation.signs box12806_10_gram13_run0 0 0 3 11 (-139059443395828) true = box12806_10_gram13_right := by decide +kernel

private def box12806_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram13_left.bind (run row12806Orientation.signs 18 0x4253324021b4b18381734253b243324042b542ba87b3b7a1b2a1b1838543814353b484b3))).map Grid.toRows)
private def box12806_10_gram14_run0 : Option (Grid 12) := box12806_10_gram14_run0Rows.map Grid.ofRows
private theorem box12806_10_gram14_run0_eq : (box12806_10_gram13_left.bind (run row12806Orientation.signs 18 0x4253324021b4b18381734253b243324042b542ba87b3b7a1b2a1b1838543814353b484b3)) = box12806_10_gram14_run0 := by decide +kernel

private theorem box12806_10_gram14_run : box12806_10_gram13_left.bind (run row12806Orientation.signs 18 0x4253324021b4b18381734253b243324042b542ba87b3b7a1b2a1b1838543814353b484b3) = box12806_10_gram14_run0 :=
  box12806_10_gram14_run0_eq

private def box12806_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram14_run0 0 0 3 4 (46685152228993) false).map Grid.toRows)
private def box12806_10_gram14_left : Option (Grid 12) := box12806_10_gram14_leftRows.map Grid.ofRows
private theorem box12806_10_gram14_left_eq : splitChild? row12806Orientation.signs box12806_10_gram14_run0 0 0 3 4 (46685152228993) false = box12806_10_gram14_left := by decide +kernel

private def box12806_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram14_run0 0 0 3 4 (46685152228993) true).map Grid.toRows)
private def box12806_10_gram14_right : Option (Grid 12) := box12806_10_gram14_rightRows.map Grid.ofRows
private theorem box12806_10_gram14_right_eq : splitChild? row12806Orientation.signs box12806_10_gram14_run0 0 0 3 4 (46685152228993) true = box12806_10_gram14_right := by decide +kernel

private def box12806_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram14_left.bind (run row12806Orientation.signs 21 0x32a7729697539543924393b8b94393b893854253b943854332409385a3b453b4938484b3845342534031))).map Grid.toRows)
private def box12806_10_gram15_run0 : Option (Grid 12) := box12806_10_gram15_run0Rows.map Grid.ofRows
private theorem box12806_10_gram15_run0_eq : (box12806_10_gram14_left.bind (run row12806Orientation.signs 21 0x32a7729697539543924393b8b94393b893854253b943854332409385a3b453b4938484b3845342534031)) = box12806_10_gram15_run0 := by decide +kernel

private theorem box12806_10_gram15_run : box12806_10_gram14_left.bind (run row12806Orientation.signs 21 0x32a7729697539543924393b8b94393b893854253b943854332409385a3b453b4938484b3845342534031) = box12806_10_gram15_run0 :=
  box12806_10_gram15_run0_eq

def box12806_10_gram15 : Tree 12 := .close 21 0x32a7729697539543924393b8b94393b893854253b943854332409385a3b453b4938484b3845342534031
private theorem box12806_10_gram15_checked : box12806_10_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12806_10_gram15_run (by decide +kernel)

private def box12806_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram14_right.bind (run row12806Orientation.signs 18 0xa073a342a042704232417231423140317430213043203210214372a13241a04140312130))).map Grid.toRows)
private def box12806_10_gram16_run0 : Option (Grid 12) := box12806_10_gram16_run0Rows.map Grid.ofRows
private theorem box12806_10_gram16_run0_eq : (box12806_10_gram14_right.bind (run row12806Orientation.signs 18 0xa073a342a042704232417231423140317430213043203210214372a13241a04140312130)) = box12806_10_gram16_run0 := by decide +kernel

private theorem box12806_10_gram16_run : box12806_10_gram14_right.bind (run row12806Orientation.signs 18 0xa073a342a042704232417231423140317430213043203210214372a13241a04140312130) = box12806_10_gram16_run0 :=
  box12806_10_gram16_run0_eq

def box12806_10_gram16 : Tree 12 := .close 18 0xa073a342a042704232417231423140317430213043203210214372a13241a04140312130
private theorem box12806_10_gram16_checked : box12806_10_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram16_run (by decide +kernel)

def box12806_10_gram14 : Tree 12 := .split 18 0x4253324021b4b18381734253b243324042b542ba87b3b7a1b2a1b1838543814353b484b3 3 4 (46685152228993) box12806_10_gram15 box12806_10_gram16
private theorem box12806_10_gram14_checked : box12806_10_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram14_run box12806_10_gram14_left_eq box12806_10_gram14_right_eq box12806_10_gram15_checked box12806_10_gram16_checked

private def box12806_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram13_right.bind (run row12806Orientation.signs 24 0x312032b421b4b183425381434321213032b421b44253b24332404253324042b5b2a142bab1838143b2a153b484b3b183))).map Grid.toRows)
private def box12806_10_gram17_run0 : Option (Grid 12) := box12806_10_gram17_run0Rows.map Grid.ofRows
private theorem box12806_10_gram17_run0_eq : (box12806_10_gram13_right.bind (run row12806Orientation.signs 24 0x312032b421b4b183425381434321213032b421b44253b24332404253324042b5b2a142bab1838143b2a153b484b3b183)) = box12806_10_gram17_run0 := by decide +kernel

private theorem box12806_10_gram17_run : box12806_10_gram13_right.bind (run row12806Orientation.signs 24 0x312032b421b4b183425381434321213032b421b44253b24332404253324042b5b2a142bab1838143b2a153b484b3b183) = box12806_10_gram17_run0 :=
  box12806_10_gram17_run0_eq

def box12806_10_gram17 : Tree 12 := .close 24 0x312032b421b4b183425381434321213032b421b44253b24332404253324042b5b2a142bab1838143b2a153b484b3b183
private theorem box12806_10_gram17_checked : box12806_10_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram17_run (by decide +kernel)

def box12806_10_gram13 : Tree 12 := .split 5 0x814353baa3b484b34031 3 11 (-139059443395828) box12806_10_gram14 box12806_10_gram17
private theorem box12806_10_gram13_checked : box12806_10_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram13_run box12806_10_gram13_left_eq box12806_10_gram13_right_eq box12806_10_gram14_checked box12806_10_gram17_checked

private def box12806_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram12_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_10_gram18_run0 : Option (Grid 12) := box12806_10_gram18_run0Rows.map Grid.ofRows
private theorem box12806_10_gram18_run0_eq : (box12806_10_gram12_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_10_gram18_run0 := by decide +kernel

private theorem box12806_10_gram18_run : box12806_10_gram12_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_10_gram18_run0 :=
  box12806_10_gram18_run0_eq

def box12806_10_gram18 : Tree 12 := .close 2 0x43204031
private theorem box12806_10_gram18_checked : box12806_10_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram18_run (by decide +kernel)

def box12806_10_gram12 : Tree 12 := .split 0 0x0 3 4 (68964585593736) box12806_10_gram13 box12806_10_gram18
private theorem box12806_10_gram12_checked : box12806_10_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12806_10_gram12_run box12806_10_gram12_left_eq box12806_10_gram12_right_eq box12806_10_gram13_checked box12806_10_gram18_checked

def box12806_10_gram2 : Tree 12 := .split 0 0x0 3 11 (-161990188302143) box12806_10_gram3 box12806_10_gram12
private theorem box12806_10_gram2_checked : box12806_10_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram2_run box12806_10_gram2_left_eq box12806_10_gram2_right_eq box12806_10_gram3_checked box12806_10_gram12_checked

private def box12806_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram1_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_10_gram19_run0 : Option (Grid 12) := box12806_10_gram19_run0Rows.map Grid.ofRows
private theorem box12806_10_gram19_run0_eq : (box12806_10_gram1_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_10_gram19_run0 := by decide +kernel

private theorem box12806_10_gram19_run : box12806_10_gram1_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_10_gram19_run0 :=
  box12806_10_gram19_run0_eq

def box12806_10_gram19 : Tree 12 := .close 1 0x3041
private theorem box12806_10_gram19_checked : box12806_10_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram19_run (by decide +kernel)

def box12806_10_gram1 : Tree 12 := .split 0 0x0 3 4 (113523452323222) box12806_10_gram2 box12806_10_gram19
private theorem box12806_10_gram1_checked : box12806_10_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram1_run box12806_10_gram1_left_eq box12806_10_gram1_right_eq box12806_10_gram2_checked box12806_10_gram19_checked

private def box12806_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram0_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_10_gram20_run0 : Option (Grid 12) := box12806_10_gram20_run0Rows.map Grid.ofRows
private theorem box12806_10_gram20_run0_eq : (box12806_10_gram0_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_10_gram20_run0 := by decide +kernel

private theorem box12806_10_gram20_run : box12806_10_gram0_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_10_gram20_run0 :=
  box12806_10_gram20_run0_eq

private def box12806_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram20_run0 0 0 3 4 (108672282277017) false).map Grid.toRows)
private def box12806_10_gram20_left : Option (Grid 12) := box12806_10_gram20_leftRows.map Grid.ofRows
private theorem box12806_10_gram20_left_eq : splitChild? row12806Orientation.signs box12806_10_gram20_run0 0 0 3 4 (108672282277017) false = box12806_10_gram20_left := by decide +kernel

private def box12806_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram20_run0 0 0 3 4 (108672282277017) true).map Grid.toRows)
private def box12806_10_gram20_right : Option (Grid 12) := box12806_10_gram20_rightRows.map Grid.ofRows
private theorem box12806_10_gram20_right_eq : splitChild? row12806Orientation.signs box12806_10_gram20_run0 0 0 3 4 (108672282277017) true = box12806_10_gram20_right := by decide +kernel

private theorem box12806_10_gram21_run : box12806_10_gram20_left.bind (run row12806Orientation.signs 0 0x0) = box12806_10_gram20_left :=
  run_from_zero row12806Orientation.signs 0 box12806_10_gram20_left

private def box12806_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram20_left 0 0 3 11 (-70267208676881) false).map Grid.toRows)
private def box12806_10_gram21_left : Option (Grid 12) := box12806_10_gram21_leftRows.map Grid.ofRows
private theorem box12806_10_gram21_left_eq : splitChild? row12806Orientation.signs box12806_10_gram20_left 0 0 3 11 (-70267208676881) false = box12806_10_gram21_left := by decide +kernel

private def box12806_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram20_left 0 0 3 11 (-70267208676881) true).map Grid.toRows)
private def box12806_10_gram21_right : Option (Grid 12) := box12806_10_gram21_rightRows.map Grid.ofRows
private theorem box12806_10_gram21_right_eq : splitChild? row12806Orientation.signs box12806_10_gram20_left 0 0 3 11 (-70267208676881) true = box12806_10_gram21_right := by decide +kernel

private def box12806_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_10_gram22_run0 : Option (Grid 12) := box12806_10_gram22_run0Rows.map Grid.ofRows
private theorem box12806_10_gram22_run0_eq : (box12806_10_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_10_gram22_run0 := by decide +kernel

private theorem box12806_10_gram22_run : box12806_10_gram21_left.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_10_gram22_run0 :=
  box12806_10_gram22_run0_eq

private def box12806_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram22_run0 0 0 3 4 (66539000570633) false).map Grid.toRows)
private def box12806_10_gram22_left : Option (Grid 12) := box12806_10_gram22_leftRows.map Grid.ofRows
private theorem box12806_10_gram22_left_eq : splitChild? row12806Orientation.signs box12806_10_gram22_run0 0 0 3 4 (66539000570633) false = box12806_10_gram22_left := by decide +kernel

private def box12806_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram22_run0 0 0 3 4 (66539000570633) true).map Grid.toRows)
private def box12806_10_gram22_right : Option (Grid 12) := box12806_10_gram22_rightRows.map Grid.ofRows
private theorem box12806_10_gram22_right_eq : splitChild? row12806Orientation.signs box12806_10_gram22_run0 0 0 3 4 (66539000570633) true = box12806_10_gram22_right := by decide +kernel

private def box12806_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031))).map Grid.toRows)
private def box12806_10_gram23_run0 : Option (Grid 12) := box12806_10_gram23_run0Rows.map Grid.ofRows
private theorem box12806_10_gram23_run0_eq : (box12806_10_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031)) = box12806_10_gram23_run0 := by decide +kernel

private theorem box12806_10_gram23_run : box12806_10_gram22_left.bind (run row12806Orientation.signs 3 0x8143a0414031) = box12806_10_gram23_run0 :=
  box12806_10_gram23_run0_eq

private def box12806_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram23_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
private def box12806_10_gram23_left : Option (Grid 12) := box12806_10_gram23_leftRows.map Grid.ofRows
private theorem box12806_10_gram23_left_eq : splitChild? row12806Orientation.signs box12806_10_gram23_run0 0 0 3 11 (-93197953583197) false = box12806_10_gram23_left := by decide +kernel

private def box12806_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram23_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
private def box12806_10_gram23_right : Option (Grid 12) := box12806_10_gram23_rightRows.map Grid.ofRows
private theorem box12806_10_gram23_right_eq : splitChild? row12806Orientation.signs box12806_10_gram23_run0 0 0 3 11 (-93197953583197) true = box12806_10_gram23_right := by decide +kernel

private def box12806_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram23_left.bind (run row12806Orientation.signs 14 0x312032b421b44253324042b5b2a142bab1838143b2a153b484b3b183))).map Grid.toRows)
private def box12806_10_gram24_run0 : Option (Grid 12) := box12806_10_gram24_run0Rows.map Grid.ofRows
private theorem box12806_10_gram24_run0_eq : (box12806_10_gram23_left.bind (run row12806Orientation.signs 14 0x312032b421b44253324042b5b2a142bab1838143b2a153b484b3b183)) = box12806_10_gram24_run0 := by decide +kernel

private theorem box12806_10_gram24_run : box12806_10_gram23_left.bind (run row12806Orientation.signs 14 0x312032b421b44253324042b5b2a142bab1838143b2a153b484b3b183) = box12806_10_gram24_run0 :=
  box12806_10_gram24_run0_eq

def box12806_10_gram24 : Tree 12 := .close 14 0x312032b421b44253324042b5b2a142bab1838143b2a153b484b3b183
private theorem box12806_10_gram24_checked : box12806_10_gram24.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12806_10_gram24_run (by decide +kernel)

private def box12806_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram23_right.bind (run row12806Orientation.signs 17 0x312032b421b44253324042b5b2a142bab1838143b2a121a053b4a0b484b3b183b043))).map Grid.toRows)
private def box12806_10_gram25_run0 : Option (Grid 12) := box12806_10_gram25_run0Rows.map Grid.ofRows
private theorem box12806_10_gram25_run0_eq : (box12806_10_gram23_right.bind (run row12806Orientation.signs 17 0x312032b421b44253324042b5b2a142bab1838143b2a121a053b4a0b484b3b183b043)) = box12806_10_gram25_run0 := by decide +kernel

private theorem box12806_10_gram25_run : box12806_10_gram23_right.bind (run row12806Orientation.signs 17 0x312032b421b44253324042b5b2a142bab1838143b2a121a053b4a0b484b3b183b043) = box12806_10_gram25_run0 :=
  box12806_10_gram25_run0_eq

def box12806_10_gram25 : Tree 12 := .close 17 0x312032b421b44253324042b5b2a142bab1838143b2a121a053b4a0b484b3b183b043
private theorem box12806_10_gram25_checked : box12806_10_gram25.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram25_run (by decide +kernel)

def box12806_10_gram23 : Tree 12 := .split 3 0x8143a0414031 3 11 (-93197953583197) box12806_10_gram24 box12806_10_gram25
private theorem box12806_10_gram23_checked : box12806_10_gram23.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram23_run box12806_10_gram23_left_eq box12806_10_gram23_right_eq box12806_10_gram24_checked box12806_10_gram25_checked

private def box12806_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram22_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_10_gram26_run0 : Option (Grid 12) := box12806_10_gram26_run0Rows.map Grid.ofRows
private theorem box12806_10_gram26_run0_eq : (box12806_10_gram22_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_10_gram26_run0 := by decide +kernel

private theorem box12806_10_gram26_run : box12806_10_gram22_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_10_gram26_run0 :=
  box12806_10_gram26_run0_eq

def box12806_10_gram26 : Tree 12 := .close 2 0x43204031
private theorem box12806_10_gram26_checked : box12806_10_gram26.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram26_run (by decide +kernel)

def box12806_10_gram22 : Tree 12 := .split 2 0x53baa3b4 3 4 (66539000570633) box12806_10_gram23 box12806_10_gram26
private theorem box12806_10_gram22_checked : box12806_10_gram22.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram22_run box12806_10_gram22_left_eq box12806_10_gram22_right_eq box12806_10_gram23_checked box12806_10_gram26_checked

private def box12806_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram21_right.bind (run row12806Orientation.signs 2 0x53baa3b4))).map Grid.toRows)
private def box12806_10_gram27_run0 : Option (Grid 12) := box12806_10_gram27_run0Rows.map Grid.ofRows
private theorem box12806_10_gram27_run0_eq : (box12806_10_gram21_right.bind (run row12806Orientation.signs 2 0x53baa3b4)) = box12806_10_gram27_run0 := by decide +kernel

private theorem box12806_10_gram27_run : box12806_10_gram21_right.bind (run row12806Orientation.signs 2 0x53baa3b4) = box12806_10_gram27_run0 :=
  box12806_10_gram27_run0_eq

private def box12806_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram27_run0 0 0 3 4 (66539000570633) false).map Grid.toRows)
private def box12806_10_gram27_left : Option (Grid 12) := box12806_10_gram27_leftRows.map Grid.ofRows
private theorem box12806_10_gram27_left_eq : splitChild? row12806Orientation.signs box12806_10_gram27_run0 0 0 3 4 (66539000570633) false = box12806_10_gram27_left := by decide +kernel

private def box12806_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_10_gram27_run0 0 0 3 4 (66539000570633) true).map Grid.toRows)
private def box12806_10_gram27_right : Option (Grid 12) := box12806_10_gram27_rightRows.map Grid.ofRows
private theorem box12806_10_gram27_right_eq : splitChild? row12806Orientation.signs box12806_10_gram27_run0 0 0 3 4 (66539000570633) true = box12806_10_gram27_right := by decide +kernel

private def box12806_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram27_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031))).map Grid.toRows)
private def box12806_10_gram28_run0 : Option (Grid 12) := box12806_10_gram28_run0Rows.map Grid.ofRows
private theorem box12806_10_gram28_run0_eq : (box12806_10_gram27_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031)) = box12806_10_gram28_run0 := by decide +kernel

private theorem box12806_10_gram28_run : box12806_10_gram27_left.bind (run row12806Orientation.signs 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031) = box12806_10_gram28_run0 :=
  box12806_10_gram28_run0_eq

def box12806_10_gram28 : Tree 12 := .close 15 0x432032b44253321042bab24321a042ba53b4a0b4b243b0435341a0414031
private theorem box12806_10_gram28_checked : box12806_10_gram28.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box12806_10_gram28_run (by decide +kernel)

private def box12806_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031))).map Grid.toRows)
private def box12806_10_gram29_run0 : Option (Grid 12) := box12806_10_gram29_run0Rows.map Grid.ofRows
private theorem box12806_10_gram29_run0_eq : (box12806_10_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031)) = box12806_10_gram29_run0 := by decide +kernel

private theorem box12806_10_gram29_run : box12806_10_gram27_right.bind (run row12806Orientation.signs 4 0x10b4b143b0434031) = box12806_10_gram29_run0 :=
  box12806_10_gram29_run0_eq

def box12806_10_gram29 : Tree 12 := .close 4 0x10b4b143b0434031
private theorem box12806_10_gram29_checked : box12806_10_gram29.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram29_run (by decide +kernel)

def box12806_10_gram27 : Tree 12 := .split 2 0x53baa3b4 3 4 (66539000570633) box12806_10_gram28 box12806_10_gram29
private theorem box12806_10_gram27_checked : box12806_10_gram27.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box12806_10_gram27_run box12806_10_gram27_left_eq box12806_10_gram27_right_eq box12806_10_gram28_checked box12806_10_gram29_checked

def box12806_10_gram21 : Tree 12 := .split 0 0x0 3 11 (-70267208676881) box12806_10_gram22 box12806_10_gram27
private theorem box12806_10_gram21_checked : box12806_10_gram21.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box12806_10_gram21_run box12806_10_gram21_left_eq box12806_10_gram21_right_eq box12806_10_gram22_checked box12806_10_gram27_checked

private def box12806_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_10_gram20_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_10_gram30_run0 : Option (Grid 12) := box12806_10_gram30_run0Rows.map Grid.ofRows
private theorem box12806_10_gram30_run0_eq : (box12806_10_gram20_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_10_gram30_run0 := by decide +kernel

private theorem box12806_10_gram30_run : box12806_10_gram20_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_10_gram30_run0 :=
  box12806_10_gram30_run0_eq

def box12806_10_gram30 : Tree 12 := .close 1 0x3041
private theorem box12806_10_gram30_checked : box12806_10_gram30.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12806_10_gram30_run (by decide +kernel)

def box12806_10_gram20 : Tree 12 := .split 1 0xb083 3 4 (108672282277017) box12806_10_gram21 box12806_10_gram30
private theorem box12806_10_gram20_checked : box12806_10_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12806_10_gram20_run box12806_10_gram20_left_eq box12806_10_gram20_right_eq box12806_10_gram21_checked box12806_10_gram30_checked

def box12806_10_gram0 : Tree 12 := .split 10 0x321021303210213032102130321021304295b1a4 3 11 (-116128698489512) box12806_10_gram1 box12806_10_gram20
private theorem box12806_10_gram0_checked : box12806_10_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_10_start = true :=
  Tree.checkToFrom_split_eq box12806_10_gram0_run box12806_10_gram0_left_eq box12806_10_gram0_right_eq box12806_10_gram1_checked box12806_10_gram20_checked

def box12806_10 : CoherenceTree 12 := .box box12806_10_gram0

theorem box12806_10_checked : box12806_10.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12806_10_gram0)
    box12806_10_start_eq box12806_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
