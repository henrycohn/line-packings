module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12271_0_start : Option (Grid 12) := box12271_0_startRows.map Grid.ofRows
private theorem box12271_0_start_eq : (some (angleStart row12271Pattern row12271Cuts (203787883138514, 204157319045446))) = box12271_0_start := by decide +kernel

private def box12271_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_start.bind (run row12271Orientation.signs 15 0x82b5b285321082b5b2852130321082b5b28521303210b3a882b5b2852130))).map Grid.toRows)
private def box12271_0_gram0_run0 : Option (Grid 12) := box12271_0_gram0_run0Rows.map Grid.ofRows
private theorem box12271_0_gram0_run0_eq : (box12271_0_start.bind (run row12271Orientation.signs 15 0x82b5b285321082b5b2852130321082b5b28521303210b3a882b5b2852130)) = box12271_0_gram0_run0 := by decide +kernel

private theorem box12271_0_gram0_run : box12271_0_start.bind (run row12271Orientation.signs 15 0x82b5b285321082b5b2852130321082b5b28521303210b3a882b5b2852130) = box12271_0_gram0_run0 :=
  box12271_0_gram0_run0_eq

private def box12271_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram0_run0 0 0 0 11 (9073657139398) false).map Grid.toRows)
private def box12271_0_gram0_left : Option (Grid 12) := box12271_0_gram0_leftRows.map Grid.ofRows
private theorem box12271_0_gram0_left_eq : splitChild? row12271Orientation.signs box12271_0_gram0_run0 0 0 0 11 (9073657139398) false = box12271_0_gram0_left := by decide +kernel

private def box12271_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram0_run0 0 0 0 11 (9073657139398) true).map Grid.toRows)
private def box12271_0_gram0_right : Option (Grid 12) := box12271_0_gram0_rightRows.map Grid.ofRows
private theorem box12271_0_gram0_right_eq : splitChild? row12271Orientation.signs box12271_0_gram0_run0 0 0 0 11 (9073657139398) true = box12271_0_gram0_right := by decide +kernel

private def box12271_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram0_left.bind (run row12271Orientation.signs 1 0x50b2))).map Grid.toRows)
private def box12271_0_gram1_run0 : Option (Grid 12) := box12271_0_gram1_run0Rows.map Grid.ofRows
private theorem box12271_0_gram1_run0_eq : (box12271_0_gram0_left.bind (run row12271Orientation.signs 1 0x50b2)) = box12271_0_gram1_run0 := by decide +kernel

private theorem box12271_0_gram1_run : box12271_0_gram0_left.bind (run row12271Orientation.signs 1 0x50b2) = box12271_0_gram1_run0 :=
  box12271_0_gram1_run0_eq

private def box12271_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram1_run0 0 0 0 11 (-88468173813626) false).map Grid.toRows)
private def box12271_0_gram1_left : Option (Grid 12) := box12271_0_gram1_leftRows.map Grid.ofRows
private theorem box12271_0_gram1_left_eq : splitChild? row12271Orientation.signs box12271_0_gram1_run0 0 0 0 11 (-88468173813626) false = box12271_0_gram1_left := by decide +kernel

private def box12271_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram1_run0 0 0 0 11 (-88468173813626) true).map Grid.toRows)
private def box12271_0_gram1_right : Option (Grid 12) := box12271_0_gram1_rightRows.map Grid.ofRows
private theorem box12271_0_gram1_right_eq : splitChild? row12271Orientation.signs box12271_0_gram1_run0 0 0 0 11 (-88468173813626) true = box12271_0_gram1_right := by decide +kernel

private def box12271_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram1_left.bind (run row12271Orientation.signs 2 0x50b2b380))).map Grid.toRows)
private def box12271_0_gram2_run0 : Option (Grid 12) := box12271_0_gram2_run0Rows.map Grid.ofRows
private theorem box12271_0_gram2_run0_eq : (box12271_0_gram1_left.bind (run row12271Orientation.signs 2 0x50b2b380)) = box12271_0_gram2_run0 := by decide +kernel

private theorem box12271_0_gram2_run : box12271_0_gram1_left.bind (run row12271Orientation.signs 2 0x50b2b380) = box12271_0_gram2_run0 :=
  box12271_0_gram2_run0_eq

private def box12271_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram2_run0 0 0 3 11 (-143069211978120) false).map Grid.toRows)
private def box12271_0_gram2_left : Option (Grid 12) := box12271_0_gram2_leftRows.map Grid.ofRows
private theorem box12271_0_gram2_left_eq : splitChild? row12271Orientation.signs box12271_0_gram2_run0 0 0 3 11 (-143069211978120) false = box12271_0_gram2_left := by decide +kernel

private def box12271_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram2_run0 0 0 3 11 (-143069211978120) true).map Grid.toRows)
private def box12271_0_gram2_right : Option (Grid 12) := box12271_0_gram2_rightRows.map Grid.ofRows
private theorem box12271_0_gram2_right_eq : splitChild? row12271Orientation.signs box12271_0_gram2_run0 0 0 3 11 (-143069211978120) true = box12271_0_gram2_right := by decide +kernel

private def box12271_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram2_left.bind (run row12271Orientation.signs 8 0x50b2b210b1307083875387b3b183b073))).map Grid.toRows)
private def box12271_0_gram3_run0 : Option (Grid 12) := box12271_0_gram3_run0Rows.map Grid.ofRows
private theorem box12271_0_gram3_run0_eq : (box12271_0_gram2_left.bind (run row12271Orientation.signs 8 0x50b2b210b1307083875387b3b183b073)) = box12271_0_gram3_run0 := by decide +kernel

private theorem box12271_0_gram3_run : box12271_0_gram2_left.bind (run row12271Orientation.signs 8 0x50b2b210b1307083875387b3b183b073) = box12271_0_gram3_run0 :=
  box12271_0_gram3_run0_eq

private def box12271_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram3_run0 0 0 3 11 (-173613265511783) false).map Grid.toRows)
private def box12271_0_gram3_left : Option (Grid 12) := box12271_0_gram3_leftRows.map Grid.ofRows
private theorem box12271_0_gram3_left_eq : splitChild? row12271Orientation.signs box12271_0_gram3_run0 0 0 3 11 (-173613265511783) false = box12271_0_gram3_left := by decide +kernel

private def box12271_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram3_run0 0 0 3 11 (-173613265511783) true).map Grid.toRows)
private def box12271_0_gram3_right : Option (Grid 12) := box12271_0_gram3_rightRows.map Grid.ofRows
private theorem box12271_0_gram3_right_eq : splitChild? row12271Orientation.signs box12271_0_gram3_run0 0 0 3 11 (-173613265511783) true = box12271_0_gram3_right := by decide +kernel

private def box12271_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram3_left.bind (run row12271Orientation.signs 8 0x5073753053b870b850b8708587b3b073))).map Grid.toRows)
private def box12271_0_gram4_run0 : Option (Grid 12) := box12271_0_gram4_run0Rows.map Grid.ofRows
private theorem box12271_0_gram4_run0_eq : (box12271_0_gram3_left.bind (run row12271Orientation.signs 8 0x5073753053b870b850b8708587b3b073)) = box12271_0_gram4_run0 := by decide +kernel

private theorem box12271_0_gram4_run : box12271_0_gram3_left.bind (run row12271Orientation.signs 8 0x5073753053b870b850b8708587b3b073) = box12271_0_gram4_run0 :=
  box12271_0_gram4_run0_eq

def box12271_0_gram4 : Tree 12 := .close 8 0x5073753053b870b850b8708587b3b073
private theorem box12271_0_gram4_checked : box12271_0_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram4_run (by decide +kernel)

private def box12271_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram3_right.bind (run row12271Orientation.signs 3 0x708587b370b3))).map Grid.toRows)
private def box12271_0_gram5_run0 : Option (Grid 12) := box12271_0_gram5_run0Rows.map Grid.ofRows
private theorem box12271_0_gram5_run0_eq : (box12271_0_gram3_right.bind (run row12271Orientation.signs 3 0x708587b370b3)) = box12271_0_gram5_run0 := by decide +kernel

private theorem box12271_0_gram5_run : box12271_0_gram3_right.bind (run row12271Orientation.signs 3 0x708587b370b3) = box12271_0_gram5_run0 :=
  box12271_0_gram5_run0_eq

def box12271_0_gram5 : Tree 12 := .close 3 0x708587b370b3
private theorem box12271_0_gram5_checked : box12271_0_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram5_run (by decide +kernel)

def box12271_0_gram3 : Tree 12 := .split 8 0x50b2b210b1307083875387b3b183b073 3 11 (-173613265511783) box12271_0_gram4 box12271_0_gram5
private theorem box12271_0_gram3_checked : box12271_0_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram3_run box12271_0_gram3_left_eq box12271_0_gram3_right_eq box12271_0_gram4_checked box12271_0_gram5_checked

private def box12271_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram2_right.bind (run row12271Orientation.signs 7 0xb073705350b2b25053b850b8b073))).map Grid.toRows)
private def box12271_0_gram6_run0 : Option (Grid 12) := box12271_0_gram6_run0Rows.map Grid.ofRows
private theorem box12271_0_gram6_run0_eq : (box12271_0_gram2_right.bind (run row12271Orientation.signs 7 0xb073705350b2b25053b850b8b073)) = box12271_0_gram6_run0 := by decide +kernel

private theorem box12271_0_gram6_run : box12271_0_gram2_right.bind (run row12271Orientation.signs 7 0xb073705350b2b25053b850b8b073) = box12271_0_gram6_run0 :=
  box12271_0_gram6_run0_eq

def box12271_0_gram6 : Tree 12 := .close 7 0xb073705350b2b25053b850b8b073
private theorem box12271_0_gram6_checked : box12271_0_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram6_run (by decide +kernel)

def box12271_0_gram2 : Tree 12 := .split 2 0x50b2b380 3 11 (-143069211978120) box12271_0_gram3 box12271_0_gram6
private theorem box12271_0_gram2_checked : box12271_0_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram2_run box12271_0_gram2_left_eq box12271_0_gram2_right_eq box12271_0_gram3_checked box12271_0_gram6_checked

private def box12271_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram1_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_0_gram7_run0 : Option (Grid 12) := box12271_0_gram7_run0Rows.map Grid.ofRows
private theorem box12271_0_gram7_run0_eq : (box12271_0_gram1_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_0_gram7_run0 := by decide +kernel

private theorem box12271_0_gram7_run : box12271_0_gram1_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_0_gram7_run0 :=
  box12271_0_gram7_run0_eq

private def box12271_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram7_run0 0 0 3 11 (-124298901499678) false).map Grid.toRows)
private def box12271_0_gram7_left : Option (Grid 12) := box12271_0_gram7_leftRows.map Grid.ofRows
private theorem box12271_0_gram7_left_eq : splitChild? row12271Orientation.signs box12271_0_gram7_run0 0 0 3 11 (-124298901499678) false = box12271_0_gram7_left := by decide +kernel

private def box12271_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram7_run0 0 0 3 11 (-124298901499678) true).map Grid.toRows)
private def box12271_0_gram7_right : Option (Grid 12) := box12271_0_gram7_rightRows.map Grid.ofRows
private theorem box12271_0_gram7_right_eq : splitChild? row12271Orientation.signs box12271_0_gram7_run0 0 0 3 11 (-124298901499678) true = box12271_0_gram7_right := by decide +kernel

private def box12271_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram7_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_0_gram8_run0 : Option (Grid 12) := box12271_0_gram8_run0Rows.map Grid.ofRows
private theorem box12271_0_gram8_run0_eq : (box12271_0_gram7_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_0_gram8_run0 := by decide +kernel

private theorem box12271_0_gram8_run : box12271_0_gram7_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_0_gram8_run0 :=
  box12271_0_gram8_run0_eq

private def box12271_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram8_run0 0 0 0 11 (-39697258337114) false).map Grid.toRows)
private def box12271_0_gram8_left : Option (Grid 12) := box12271_0_gram8_leftRows.map Grid.ofRows
private theorem box12271_0_gram8_left_eq : splitChild? row12271Orientation.signs box12271_0_gram8_run0 0 0 0 11 (-39697258337114) false = box12271_0_gram8_left := by decide +kernel

private def box12271_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram8_run0 0 0 0 11 (-39697258337114) true).map Grid.toRows)
private def box12271_0_gram8_right : Option (Grid 12) := box12271_0_gram8_rightRows.map Grid.ofRows
private theorem box12271_0_gram8_right_eq : splitChild? row12271Orientation.signs box12271_0_gram8_run0 0 0 0 11 (-39697258337114) true = box12271_0_gram8_right := by decide +kernel

private def box12271_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram8_left.bind (run row12271Orientation.signs 28 0x20b882b5b285b05282b0b25082b5507350b2b052b25070b850b850b2b052b25050b8b05250b850b2b05250b8b05250b8b05250b8b05250b8))).map Grid.toRows)
private def box12271_0_gram9_run0 : Option (Grid 12) := box12271_0_gram9_run0Rows.map Grid.ofRows
private theorem box12271_0_gram9_run0_eq : (box12271_0_gram8_left.bind (run row12271Orientation.signs 28 0x20b882b5b285b05282b0b25082b5507350b2b052b25070b850b850b2b052b25050b8b05250b850b2b05250b8b05250b8b05250b8b05250b8)) = box12271_0_gram9_run0 := by decide +kernel

private theorem box12271_0_gram9_run : box12271_0_gram8_left.bind (run row12271Orientation.signs 28 0x20b882b5b285b05282b0b25082b5507350b2b052b25070b850b850b2b052b25050b8b05250b850b2b05250b8b05250b8b05250b8b05250b8) = box12271_0_gram9_run0 :=
  box12271_0_gram9_run0_eq

def box12271_0_gram9 : Tree 12 := .close 28 0x20b882b5b285b05282b0b25082b5507350b2b052b25070b850b850b2b052b25050b8b05250b850b2b05250b8b05250b8b05250b8b05250b8
private theorem box12271_0_gram9_checked : box12271_0_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram9_run (by decide +kernel)

private def box12271_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram8_right.bind (run row12271Orientation.signs 22 0xb921b1302130b320b120321032b892b682b5b28582b0b280213032b882b5b28582b0b25050b882b550b2b250))).map Grid.toRows)
private def box12271_0_gram10_run0 : Option (Grid 12) := box12271_0_gram10_run0Rows.map Grid.ofRows
private theorem box12271_0_gram10_run0_eq : (box12271_0_gram8_right.bind (run row12271Orientation.signs 22 0xb921b1302130b320b120321032b892b682b5b28582b0b280213032b882b5b28582b0b25050b882b550b2b250)) = box12271_0_gram10_run0 := by decide +kernel

private theorem box12271_0_gram10_run : box12271_0_gram8_right.bind (run row12271Orientation.signs 22 0xb921b1302130b320b120321032b892b682b5b28582b0b280213032b882b5b28582b0b25050b882b550b2b250) = box12271_0_gram10_run0 :=
  box12271_0_gram10_run0_eq

def box12271_0_gram10 : Tree 12 := .close 22 0xb921b1302130b320b120321032b892b682b5b28582b0b280213032b882b5b28582b0b25050b882b550b2b250
private theorem box12271_0_gram10_checked : box12271_0_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram10_run (by decide +kernel)

def box12271_0_gram8 : Tree 12 := .split 1 0x8753 0 11 (-39697258337114) box12271_0_gram9 box12271_0_gram10
private theorem box12271_0_gram8_checked : box12271_0_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram8_run box12271_0_gram8_left_eq box12271_0_gram8_right_eq box12271_0_gram9_checked box12271_0_gram10_checked

private def box12271_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram7_right.bind (run row12271Orientation.signs 11 0x607370535062605260b36573607363b870b863b787b3))).map Grid.toRows)
private def box12271_0_gram11_run0 : Option (Grid 12) := box12271_0_gram11_run0Rows.map Grid.ofRows
private theorem box12271_0_gram11_run0_eq : (box12271_0_gram7_right.bind (run row12271Orientation.signs 11 0x607370535062605260b36573607363b870b863b787b3)) = box12271_0_gram11_run0 := by decide +kernel

private theorem box12271_0_gram11_run : box12271_0_gram7_right.bind (run row12271Orientation.signs 11 0x607370535062605260b36573607363b870b863b787b3) = box12271_0_gram11_run0 :=
  box12271_0_gram11_run0_eq

def box12271_0_gram11 : Tree 12 := .close 11 0x607370535062605260b36573607363b870b863b787b3
private theorem box12271_0_gram11_checked : box12271_0_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram11_run (by decide +kernel)

def box12271_0_gram7 : Tree 12 := .split 1 0x50b8 3 11 (-124298901499678) box12271_0_gram8 box12271_0_gram11
private theorem box12271_0_gram7_checked : box12271_0_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram7_run box12271_0_gram7_left_eq box12271_0_gram7_right_eq box12271_0_gram8_checked box12271_0_gram11_checked

def box12271_0_gram1 : Tree 12 := .split 1 0x50b2 0 11 (-88468173813626) box12271_0_gram2 box12271_0_gram7
private theorem box12271_0_gram1_checked : box12271_0_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram1_run box12271_0_gram1_left_eq box12271_0_gram1_right_eq box12271_0_gram2_checked box12271_0_gram7_checked

private theorem box12271_0_gram12_run : box12271_0_gram0_right.bind (run row12271Orientation.signs 0 0x0) = box12271_0_gram0_right :=
  run_from_zero row12271Orientation.signs 0 box12271_0_gram0_right

private def box12271_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram0_right 0 0 0 11 (106615488092422) false).map Grid.toRows)
private def box12271_0_gram12_left : Option (Grid 12) := box12271_0_gram12_leftRows.map Grid.ofRows
private theorem box12271_0_gram12_left_eq : splitChild? row12271Orientation.signs box12271_0_gram0_right 0 0 0 11 (106615488092422) false = box12271_0_gram12_left := by decide +kernel

private def box12271_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram0_right 0 0 0 11 (106615488092422) true).map Grid.toRows)
private def box12271_0_gram12_right : Option (Grid 12) := box12271_0_gram12_rightRows.map Grid.ofRows
private theorem box12271_0_gram12_right_eq : splitChild? row12271Orientation.signs box12271_0_gram0_right 0 0 0 11 (106615488092422) true = box12271_0_gram12_right := by decide +kernel

private theorem box12271_0_gram13_run : box12271_0_gram12_left.bind (run row12271Orientation.signs 0 0x0) = box12271_0_gram12_left :=
  run_from_zero row12271Orientation.signs 0 box12271_0_gram12_left

private def box12271_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram12_left 0 0 3 11 (-124298901499678) false).map Grid.toRows)
private def box12271_0_gram13_left : Option (Grid 12) := box12271_0_gram13_leftRows.map Grid.ofRows
private theorem box12271_0_gram13_left_eq : splitChild? row12271Orientation.signs box12271_0_gram12_left 0 0 3 11 (-124298901499678) false = box12271_0_gram13_left := by decide +kernel

private def box12271_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram12_left 0 0 3 11 (-124298901499678) true).map Grid.toRows)
private def box12271_0_gram13_right : Option (Grid 12) := box12271_0_gram13_rightRows.map Grid.ofRows
private theorem box12271_0_gram13_right_eq : splitChild? row12271Orientation.signs box12271_0_gram12_left 0 0 3 11 (-124298901499678) true = box12271_0_gram13_right := by decide +kernel

private theorem box12271_0_gram14_run : box12271_0_gram13_left.bind (run row12271Orientation.signs 0 0x0) = box12271_0_gram13_left :=
  run_from_zero row12271Orientation.signs 0 box12271_0_gram13_left

private def box12271_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram13_left 0 0 0 11 (57844572615910) false).map Grid.toRows)
private def box12271_0_gram14_left : Option (Grid 12) := box12271_0_gram14_leftRows.map Grid.ofRows
private theorem box12271_0_gram14_left_eq : splitChild? row12271Orientation.signs box12271_0_gram13_left 0 0 0 11 (57844572615910) false = box12271_0_gram14_left := by decide +kernel

private def box12271_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram13_left 0 0 0 11 (57844572615910) true).map Grid.toRows)
private def box12271_0_gram14_right : Option (Grid 12) := box12271_0_gram14_rightRows.map Grid.ofRows
private theorem box12271_0_gram14_right_eq : splitChild? row12271Orientation.signs box12271_0_gram13_left 0 0 0 11 (57844572615910) true = box12271_0_gram14_right := by decide +kernel

private theorem box12271_0_gram15_run : box12271_0_gram14_left.bind (run row12271Orientation.signs 0 0x0) = box12271_0_gram14_left :=
  run_from_zero row12271Orientation.signs 0 box12271_0_gram14_left

private def box12271_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram14_left 0 0 3 11 (-164228110272562) false).map Grid.toRows)
private def box12271_0_gram15_left : Option (Grid 12) := box12271_0_gram15_leftRows.map Grid.ofRows
private theorem box12271_0_gram15_left_eq : splitChild? row12271Orientation.signs box12271_0_gram14_left 0 0 3 11 (-164228110272562) false = box12271_0_gram15_left := by decide +kernel

private def box12271_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram14_left 0 0 3 11 (-164228110272562) true).map Grid.toRows)
private def box12271_0_gram15_right : Option (Grid 12) := box12271_0_gram15_rightRows.map Grid.ofRows
private theorem box12271_0_gram15_right_eq : splitChild? row12271Orientation.signs box12271_0_gram14_left 0 0 3 11 (-164228110272562) true = box12271_0_gram15_right := by decide +kernel

private def box12271_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram15_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3))).map Grid.toRows)
private def box12271_0_gram16_run0 : Option (Grid 12) := box12271_0_gram16_run0Rows.map Grid.ofRows
private theorem box12271_0_gram16_run0_eq : (box12271_0_gram15_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3)) = box12271_0_gram16_run0 := by decide +kernel

private theorem box12271_0_gram16_run : box12271_0_gram15_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3) = box12271_0_gram16_run0 :=
  box12271_0_gram16_run0_eq

private def box12271_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram16_run0 0 0 0 11 (33459114877654) false).map Grid.toRows)
private def box12271_0_gram16_left : Option (Grid 12) := box12271_0_gram16_leftRows.map Grid.ofRows
private theorem box12271_0_gram16_left_eq : splitChild? row12271Orientation.signs box12271_0_gram16_run0 0 0 0 11 (33459114877654) false = box12271_0_gram16_left := by decide +kernel

private def box12271_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram16_run0 0 0 0 11 (33459114877654) true).map Grid.toRows)
private def box12271_0_gram16_right : Option (Grid 12) := box12271_0_gram16_rightRows.map Grid.ofRows
private theorem box12271_0_gram16_right_eq : splitChild? row12271Orientation.signs box12271_0_gram16_run0 0 0 0 11 (33459114877654) true = box12271_0_gram16_right := by decide +kernel

private def box12271_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram16_left.bind (run row12271Orientation.signs 13 0x21b992b6b28591a482b021b0b25050b8b1a4a18350b281b0b130))).map Grid.toRows)
private def box12271_0_gram17_run0 : Option (Grid 12) := box12271_0_gram17_run0Rows.map Grid.ofRows
private theorem box12271_0_gram17_run0_eq : (box12271_0_gram16_left.bind (run row12271Orientation.signs 13 0x21b992b6b28591a482b021b0b25050b8b1a4a18350b281b0b130)) = box12271_0_gram17_run0 := by decide +kernel

private theorem box12271_0_gram17_run : box12271_0_gram16_left.bind (run row12271Orientation.signs 13 0x21b992b6b28591a482b021b0b25050b8b1a4a18350b281b0b130) = box12271_0_gram17_run0 :=
  box12271_0_gram17_run0_eq

def box12271_0_gram17 : Tree 12 := .close 13 0x21b992b6b28591a482b021b0b25050b8b1a4a18350b281b0b130
private theorem box12271_0_gram17_checked : box12271_0_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram17_run (by decide +kernel)

private def box12271_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram16_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130))).map Grid.toRows)
private def box12271_0_gram18_run0 : Option (Grid 12) := box12271_0_gram18_run0Rows.map Grid.ofRows
private theorem box12271_0_gram18_run0_eq : (box12271_0_gram16_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130)) = box12271_0_gram18_run0 := by decide +kernel

private theorem box12271_0_gram18_run : box12271_0_gram16_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130) = box12271_0_gram18_run0 :=
  box12271_0_gram18_run0_eq

def box12271_0_gram18 : Tree 12 := .close 6 0x10b3b052b21050b821b0b130
private theorem box12271_0_gram18_checked : box12271_0_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram18_run (by decide +kernel)

def box12271_0_gram16 : Tree 12 := .split 4 0xb1838173a3b787b3 0 11 (33459114877654) box12271_0_gram17 box12271_0_gram18
private theorem box12271_0_gram16_checked : box12271_0_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram16_run box12271_0_gram16_left_eq box12271_0_gram16_right_eq box12271_0_gram17_checked box12271_0_gram18_checked

private def box12271_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram15_right.bind (run row12271Orientation.signs 4 0xb183817363b787b3))).map Grid.toRows)
private def box12271_0_gram19_run0 : Option (Grid 12) := box12271_0_gram19_run0Rows.map Grid.ofRows
private theorem box12271_0_gram19_run0_eq : (box12271_0_gram15_right.bind (run row12271Orientation.signs 4 0xb183817363b787b3)) = box12271_0_gram19_run0 := by decide +kernel

private theorem box12271_0_gram19_run : box12271_0_gram15_right.bind (run row12271Orientation.signs 4 0xb183817363b787b3) = box12271_0_gram19_run0 :=
  box12271_0_gram19_run0_eq

private def box12271_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram19_run0 0 0 0 11 (33459114877654) false).map Grid.toRows)
private def box12271_0_gram19_left : Option (Grid 12) := box12271_0_gram19_leftRows.map Grid.ofRows
private theorem box12271_0_gram19_left_eq : splitChild? row12271Orientation.signs box12271_0_gram19_run0 0 0 0 11 (33459114877654) false = box12271_0_gram19_left := by decide +kernel

private def box12271_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram19_run0 0 0 0 11 (33459114877654) true).map Grid.toRows)
private def box12271_0_gram19_right : Option (Grid 12) := box12271_0_gram19_rightRows.map Grid.ofRows
private theorem box12271_0_gram19_right_eq : splitChild? row12271Orientation.signs box12271_0_gram19_run0 0 0 0 11 (33459114877654) true = box12271_0_gram19_right := by decide +kernel

private def box12271_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram19_left.bind (run row12271Orientation.signs 21 0x61b361b2b19292b1b921b1302130b1206120321032b892b682b5b285605282b021b0b25050b850b2b130))).map Grid.toRows)
private def box12271_0_gram20_run0 : Option (Grid 12) := box12271_0_gram20_run0Rows.map Grid.ofRows
private theorem box12271_0_gram20_run0_eq : (box12271_0_gram19_left.bind (run row12271Orientation.signs 21 0x61b361b2b19292b1b921b1302130b1206120321032b892b682b5b285605282b021b0b25050b850b2b130)) = box12271_0_gram20_run0 := by decide +kernel

private theorem box12271_0_gram20_run : box12271_0_gram19_left.bind (run row12271Orientation.signs 21 0x61b361b2b19292b1b921b1302130b1206120321032b892b682b5b285605282b021b0b25050b850b2b130) = box12271_0_gram20_run0 :=
  box12271_0_gram20_run0_eq

def box12271_0_gram20 : Tree 12 := .close 21 0x61b361b2b19292b1b921b1302130b1206120321032b892b682b5b285605282b021b0b25050b850b2b130
private theorem box12271_0_gram20_checked : box12271_0_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram20_run (by decide +kernel)

private def box12271_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram19_right.bind (run row12271Orientation.signs 25 0xb2912130b120321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b130))).map Grid.toRows)
private def box12271_0_gram21_run0 : Option (Grid 12) := box12271_0_gram21_run0Rows.map Grid.ofRows
private theorem box12271_0_gram21_run0_eq : (box12271_0_gram19_right.bind (run row12271Orientation.signs 25 0xb2912130b120321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b130)) = box12271_0_gram21_run0 := by decide +kernel

private theorem box12271_0_gram21_run : box12271_0_gram19_right.bind (run row12271Orientation.signs 25 0xb2912130b120321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b130) = box12271_0_gram21_run0 :=
  box12271_0_gram21_run0_eq

def box12271_0_gram21 : Tree 12 := .close 25 0xb2912130b120321021b932b892b682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b082b5b28582b0b130
private theorem box12271_0_gram21_checked : box12271_0_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram21_run (by decide +kernel)

def box12271_0_gram19 : Tree 12 := .split 4 0xb183817363b787b3 0 11 (33459114877654) box12271_0_gram20 box12271_0_gram21
private theorem box12271_0_gram19_checked : box12271_0_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram19_run box12271_0_gram19_left_eq box12271_0_gram19_right_eq box12271_0_gram20_checked box12271_0_gram21_checked

def box12271_0_gram15 : Tree 12 := .split 0 0x0 3 11 (-164228110272562) box12271_0_gram16 box12271_0_gram19
private theorem box12271_0_gram15_checked : box12271_0_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram15_run box12271_0_gram15_left_eq box12271_0_gram15_right_eq box12271_0_gram16_checked box12271_0_gram19_checked

private def box12271_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram14_right.bind (run row12271Orientation.signs 6 0x5120321050b821b0b130b120))).map Grid.toRows)
private def box12271_0_gram22_run0 : Option (Grid 12) := box12271_0_gram22_run0Rows.map Grid.ofRows
private theorem box12271_0_gram22_run0_eq : (box12271_0_gram14_right.bind (run row12271Orientation.signs 6 0x5120321050b821b0b130b120)) = box12271_0_gram22_run0 := by decide +kernel

private theorem box12271_0_gram22_run : box12271_0_gram14_right.bind (run row12271Orientation.signs 6 0x5120321050b821b0b130b120) = box12271_0_gram22_run0 :=
  box12271_0_gram22_run0_eq

private def box12271_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram22_run0 0 0 3 11 (-158279679515891) false).map Grid.toRows)
private def box12271_0_gram22_left : Option (Grid 12) := box12271_0_gram22_leftRows.map Grid.ofRows
private theorem box12271_0_gram22_left_eq : splitChild? row12271Orientation.signs box12271_0_gram22_run0 0 0 3 11 (-158279679515891) false = box12271_0_gram22_left := by decide +kernel

private def box12271_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram22_run0 0 0 3 11 (-158279679515891) true).map Grid.toRows)
private def box12271_0_gram22_right : Option (Grid 12) := box12271_0_gram22_rightRows.map Grid.ofRows
private theorem box12271_0_gram22_right_eq : splitChild? row12271Orientation.signs box12271_0_gram22_run0 0 0 3 11 (-158279679515891) true = box12271_0_gram22_right := by decide +kernel

private def box12271_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram22_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_0_gram23_run0 : Option (Grid 12) := box12271_0_gram23_run0Rows.map Grid.ofRows
private theorem box12271_0_gram23_run0_eq : (box12271_0_gram22_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_0_gram23_run0 := by decide +kernel

private theorem box12271_0_gram23_run : box12271_0_gram22_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_0_gram23_run0 :=
  box12271_0_gram23_run0_eq

def box12271_0_gram23 : Tree 12 := .close 1 0xb130
private theorem box12271_0_gram23_checked : box12271_0_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram23_run (by decide +kernel)

private def box12271_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram22_right.bind (run row12271Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12271_0_gram24_run0 : Option (Grid 12) := box12271_0_gram24_run0Rows.map Grid.ofRows
private theorem box12271_0_gram24_run0_eq : (box12271_0_gram22_right.bind (run row12271Orientation.signs 1 0xa3b7)) = box12271_0_gram24_run0 := by decide +kernel

private theorem box12271_0_gram24_run : box12271_0_gram22_right.bind (run row12271Orientation.signs 1 0xa3b7) = box12271_0_gram24_run0 :=
  box12271_0_gram24_run0_eq

private def box12271_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram24_run0 0 0 0 11 (82230030354166) false).map Grid.toRows)
private def box12271_0_gram24_left : Option (Grid 12) := box12271_0_gram24_leftRows.map Grid.ofRows
private theorem box12271_0_gram24_left_eq : splitChild? row12271Orientation.signs box12271_0_gram24_run0 0 0 0 11 (82230030354166) false = box12271_0_gram24_left := by decide +kernel

private def box12271_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram24_run0 0 0 0 11 (82230030354166) true).map Grid.toRows)
private def box12271_0_gram24_right : Option (Grid 12) := box12271_0_gram24_rightRows.map Grid.ofRows
private theorem box12271_0_gram24_right_eq : splitChild? row12271Orientation.signs box12271_0_gram24_run0 0 0 0 11 (82230030354166) true = box12271_0_gram24_right := by decide +kernel

private def box12271_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram24_left.bind (run row12271Orientation.signs 4 0x5120321050b821b0))).map Grid.toRows)
private def box12271_0_gram25_run0 : Option (Grid 12) := box12271_0_gram25_run0Rows.map Grid.ofRows
private theorem box12271_0_gram25_run0_eq : (box12271_0_gram24_left.bind (run row12271Orientation.signs 4 0x5120321050b821b0)) = box12271_0_gram25_run0 := by decide +kernel

private theorem box12271_0_gram25_run : box12271_0_gram24_left.bind (run row12271Orientation.signs 4 0x5120321050b821b0) = box12271_0_gram25_run0 :=
  box12271_0_gram25_run0_eq

private def box12271_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram25_run0 0 0 3 11 (-141289290507785) false).map Grid.toRows)
private def box12271_0_gram25_left : Option (Grid 12) := box12271_0_gram25_leftRows.map Grid.ofRows
private theorem box12271_0_gram25_left_eq : splitChild? row12271Orientation.signs box12271_0_gram25_run0 0 0 3 11 (-141289290507785) false = box12271_0_gram25_left := by decide +kernel

private def box12271_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram25_run0 0 0 3 11 (-141289290507785) true).map Grid.toRows)
private def box12271_0_gram25_right : Option (Grid 12) := box12271_0_gram25_rightRows.map Grid.ofRows
private theorem box12271_0_gram25_right_eq : splitChild? row12271Orientation.signs box12271_0_gram25_run0 0 0 3 11 (-141289290507785) true = box12271_0_gram25_right := by decide +kernel

private def box12271_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram25_left.bind (run row12271Orientation.signs 10 0xb152513251b02130b21053b832b882b5b230b130))).map Grid.toRows)
private def box12271_0_gram26_run0 : Option (Grid 12) := box12271_0_gram26_run0Rows.map Grid.ofRows
private theorem box12271_0_gram26_run0_eq : (box12271_0_gram25_left.bind (run row12271Orientation.signs 10 0xb152513251b02130b21053b832b882b5b230b130)) = box12271_0_gram26_run0 := by decide +kernel

private theorem box12271_0_gram26_run : box12271_0_gram25_left.bind (run row12271Orientation.signs 10 0xb152513251b02130b21053b832b882b5b230b130) = box12271_0_gram26_run0 :=
  box12271_0_gram26_run0_eq

def box12271_0_gram26 : Tree 12 := .close 10 0xb152513251b02130b21053b832b882b5b230b130
private theorem box12271_0_gram26_checked : box12271_0_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram26_run (by decide +kernel)

private def box12271_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram25_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a2737253a153a2b051b093b853b8a8b7a3b787b3a5b3a0b3))).map Grid.toRows)
private def box12271_0_gram27_run0 : Option (Grid 12) := box12271_0_gram27_run0Rows.map Grid.ofRows
private theorem box12271_0_gram27_run0_eq : (box12271_0_gram25_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a2737253a153a2b051b093b853b8a8b7a3b787b3a5b3a0b3)) = box12271_0_gram27_run0 := by decide +kernel

private theorem box12271_0_gram27_run : box12271_0_gram25_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a2737253a153a2b051b093b853b8a8b7a3b787b3a5b3a0b3) = box12271_0_gram27_run0 :=
  box12271_0_gram27_run0_eq

def box12271_0_gram27 : Tree 12 := .close 18 0x21b992b6b28591a482a3a983a2737253a153a2b051b093b853b8a8b7a3b787b3a5b3a0b3
private theorem box12271_0_gram27_checked : box12271_0_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram27_run (by decide +kernel)

def box12271_0_gram25 : Tree 12 := .split 4 0x5120321050b821b0 3 11 (-141289290507785) box12271_0_gram26 box12271_0_gram27
private theorem box12271_0_gram25_checked : box12271_0_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram25_run box12271_0_gram25_left_eq box12271_0_gram25_right_eq box12271_0_gram26_checked box12271_0_gram27_checked

private def box12271_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram24_right.bind (run row12271Orientation.signs 13 0x321021b932b892b682b591b292b1b25151b021b0b230b130b120))).map Grid.toRows)
private def box12271_0_gram28_run0 : Option (Grid 12) := box12271_0_gram28_run0Rows.map Grid.ofRows
private theorem box12271_0_gram28_run0_eq : (box12271_0_gram24_right.bind (run row12271Orientation.signs 13 0x321021b932b892b682b591b292b1b25151b021b0b230b130b120)) = box12271_0_gram28_run0 := by decide +kernel

private theorem box12271_0_gram28_run : box12271_0_gram24_right.bind (run row12271Orientation.signs 13 0x321021b932b892b682b591b292b1b25151b021b0b230b130b120) = box12271_0_gram28_run0 :=
  box12271_0_gram28_run0_eq

def box12271_0_gram28 : Tree 12 := .close 13 0x321021b932b892b682b591b292b1b25151b021b0b230b130b120
private theorem box12271_0_gram28_checked : box12271_0_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram28_run (by decide +kernel)

def box12271_0_gram24 : Tree 12 := .split 1 0xa3b7 0 11 (82230030354166) box12271_0_gram25 box12271_0_gram28
private theorem box12271_0_gram24_checked : box12271_0_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram24_run box12271_0_gram24_left_eq box12271_0_gram24_right_eq box12271_0_gram25_checked box12271_0_gram28_checked

def box12271_0_gram22 : Tree 12 := .split 6 0x5120321050b821b0b130b120 3 11 (-158279679515891) box12271_0_gram23 box12271_0_gram24
private theorem box12271_0_gram22_checked : box12271_0_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram22_run box12271_0_gram22_left_eq box12271_0_gram22_right_eq box12271_0_gram23_checked box12271_0_gram24_checked

def box12271_0_gram14 : Tree 12 := .split 0 0x0 0 11 (57844572615910) box12271_0_gram15 box12271_0_gram22
private theorem box12271_0_gram14_checked : box12271_0_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram14_run box12271_0_gram14_left_eq box12271_0_gram14_right_eq box12271_0_gram15_checked box12271_0_gram22_checked

private def box12271_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram13_right.bind (run row12271Orientation.signs 6 0x657393b863b893b763b787b3))).map Grid.toRows)
private def box12271_0_gram29_run0 : Option (Grid 12) := box12271_0_gram29_run0Rows.map Grid.ofRows
private theorem box12271_0_gram29_run0_eq : (box12271_0_gram13_right.bind (run row12271Orientation.signs 6 0x657393b863b893b763b787b3)) = box12271_0_gram29_run0 := by decide +kernel

private theorem box12271_0_gram29_run : box12271_0_gram13_right.bind (run row12271Orientation.signs 6 0x657393b863b893b763b787b3) = box12271_0_gram29_run0 :=
  box12271_0_gram29_run0_eq

private def box12271_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram29_run0 0 0 0 11 (57844572615910) false).map Grid.toRows)
private def box12271_0_gram29_left : Option (Grid 12) := box12271_0_gram29_leftRows.map Grid.ofRows
private theorem box12271_0_gram29_left_eq : splitChild? row12271Orientation.signs box12271_0_gram29_run0 0 0 0 11 (57844572615910) false = box12271_0_gram29_left := by decide +kernel

private def box12271_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram29_run0 0 0 0 11 (57844572615910) true).map Grid.toRows)
private def box12271_0_gram29_right : Option (Grid 12) := box12271_0_gram29_rightRows.map Grid.ofRows
private theorem box12271_0_gram29_right_eq : splitChild? row12271Orientation.signs box12271_0_gram29_run0 0 0 0 11 (57844572615910) true = box12271_0_gram29_right := by decide +kernel

private def box12271_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram29_left.bind (run row12271Orientation.signs 13 0x60b3607363b0b360b63063b8607386b063b0605270b850b850b2))).map Grid.toRows)
private def box12271_0_gram30_run0 : Option (Grid 12) := box12271_0_gram30_run0Rows.map Grid.ofRows
private theorem box12271_0_gram30_run0_eq : (box12271_0_gram29_left.bind (run row12271Orientation.signs 13 0x60b3607363b0b360b63063b8607386b063b0605270b850b850b2)) = box12271_0_gram30_run0 := by decide +kernel

private theorem box12271_0_gram30_run : box12271_0_gram29_left.bind (run row12271Orientation.signs 13 0x60b3607363b0b360b63063b8607386b063b0605270b850b850b2) = box12271_0_gram30_run0 :=
  box12271_0_gram30_run0_eq

def box12271_0_gram30 : Tree 12 := .close 13 0x60b3607363b0b360b63063b8607386b063b0605270b850b850b2
private theorem box12271_0_gram30_checked : box12271_0_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram30_run (by decide +kernel)

private def box12271_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b120))).map Grid.toRows)
private def box12271_0_gram31_run0 : Option (Grid 12) := box12271_0_gram31_run0Rows.map Grid.ofRows
private theorem box12271_0_gram31_run0_eq : (box12271_0_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b120)) = box12271_0_gram31_run0 := by decide +kernel

private theorem box12271_0_gram31_run : box12271_0_gram29_right.bind (run row12271Orientation.signs 3 0x90b850b8b120) = box12271_0_gram31_run0 :=
  box12271_0_gram31_run0_eq

private def box12271_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram31_run0 0 0 3 11 (-84369692726794) false).map Grid.toRows)
private def box12271_0_gram31_left : Option (Grid 12) := box12271_0_gram31_leftRows.map Grid.ofRows
private theorem box12271_0_gram31_left_eq : splitChild? row12271Orientation.signs box12271_0_gram31_run0 0 0 3 11 (-84369692726794) false = box12271_0_gram31_left := by decide +kernel

private def box12271_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram31_run0 0 0 3 11 (-84369692726794) true).map Grid.toRows)
private def box12271_0_gram31_right : Option (Grid 12) := box12271_0_gram31_rightRows.map Grid.ofRows
private theorem box12271_0_gram31_right_eq : splitChild? row12271Orientation.signs box12271_0_gram31_run0 0 0 3 11 (-84369692726794) true = box12271_0_gram31_right := by decide +kernel

private def box12271_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram31_left.bind (run row12271Orientation.signs 23 0x90719731903191b0931091a4b193a9839031931090b670b66052903165a791a4a9b3a5b3a17353b8a3b7a6b3b130))).map Grid.toRows)
private def box12271_0_gram32_run0 : Option (Grid 12) := box12271_0_gram32_run0Rows.map Grid.ofRows
private theorem box12271_0_gram32_run0_eq : (box12271_0_gram31_left.bind (run row12271Orientation.signs 23 0x90719731903191b0931091a4b193a9839031931090b670b66052903165a791a4a9b3a5b3a17353b8a3b7a6b3b130)) = box12271_0_gram32_run0 := by decide +kernel

private theorem box12271_0_gram32_run : box12271_0_gram31_left.bind (run row12271Orientation.signs 23 0x90719731903191b0931091a4b193a9839031931090b670b66052903165a791a4a9b3a5b3a17353b8a3b7a6b3b130) = box12271_0_gram32_run0 :=
  box12271_0_gram32_run0_eq

def box12271_0_gram32 : Tree 12 := .close 23 0x90719731903191b0931091a4b193a9839031931090b670b66052903165a791a4a9b3a5b3a17353b8a3b7a6b3b130
private theorem box12271_0_gram32_checked : box12271_0_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram32_run (by decide +kernel)

private def box12271_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram31_right.bind (run row12271Orientation.signs 17 0x3210219792b632b691a4a9839783a173b25393b863b853a8a375a8b387b3a5b375b3))).map Grid.toRows)
private def box12271_0_gram33_run0 : Option (Grid 12) := box12271_0_gram33_run0Rows.map Grid.ofRows
private theorem box12271_0_gram33_run0_eq : (box12271_0_gram31_right.bind (run row12271Orientation.signs 17 0x3210219792b632b691a4a9839783a173b25393b863b853a8a375a8b387b3a5b375b3)) = box12271_0_gram33_run0 := by decide +kernel

private theorem box12271_0_gram33_run : box12271_0_gram31_right.bind (run row12271Orientation.signs 17 0x3210219792b632b691a4a9839783a173b25393b863b853a8a375a8b387b3a5b375b3) = box12271_0_gram33_run0 :=
  box12271_0_gram33_run0_eq

def box12271_0_gram33 : Tree 12 := .close 17 0x3210219792b632b691a4a9839783a173b25393b863b853a8a375a8b387b3a5b375b3
private theorem box12271_0_gram33_checked : box12271_0_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram33_run (by decide +kernel)

def box12271_0_gram31 : Tree 12 := .split 3 0x90b850b8b120 3 11 (-84369692726794) box12271_0_gram32 box12271_0_gram33
private theorem box12271_0_gram31_checked : box12271_0_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram31_run box12271_0_gram31_left_eq box12271_0_gram31_right_eq box12271_0_gram32_checked box12271_0_gram33_checked

def box12271_0_gram29 : Tree 12 := .split 6 0x657393b863b893b763b787b3 0 11 (57844572615910) box12271_0_gram30 box12271_0_gram31
private theorem box12271_0_gram29_checked : box12271_0_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram29_run box12271_0_gram29_left_eq box12271_0_gram29_right_eq box12271_0_gram30_checked box12271_0_gram31_checked

def box12271_0_gram13 : Tree 12 := .split 0 0x0 3 11 (-124298901499678) box12271_0_gram14 box12271_0_gram29
private theorem box12271_0_gram13_checked : box12271_0_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box12271_0_gram13_run box12271_0_gram13_left_eq box12271_0_gram13_right_eq box12271_0_gram14_checked box12271_0_gram29_checked

private def box12271_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram12_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120))).map Grid.toRows)
private def box12271_0_gram34_run0 : Option (Grid 12) := box12271_0_gram34_run0Rows.map Grid.ofRows
private theorem box12271_0_gram34_run0_eq : (box12271_0_gram12_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120)) = box12271_0_gram34_run0 := by decide +kernel

private theorem box12271_0_gram34_run : box12271_0_gram12_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120) = box12271_0_gram34_run0 :=
  box12271_0_gram34_run0_eq

private def box12271_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram34_run0 0 0 3 11 (-95949799930114) false).map Grid.toRows)
private def box12271_0_gram34_left : Option (Grid 12) := box12271_0_gram34_leftRows.map Grid.ofRows
private theorem box12271_0_gram34_left_eq : splitChild? row12271Orientation.signs box12271_0_gram34_run0 0 0 3 11 (-95949799930114) false = box12271_0_gram34_left := by decide +kernel

private def box12271_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_0_gram34_run0 0 0 3 11 (-95949799930114) true).map Grid.toRows)
private def box12271_0_gram34_right : Option (Grid 12) := box12271_0_gram34_rightRows.map Grid.ofRows
private theorem box12271_0_gram34_right_eq : splitChild? row12271Orientation.signs box12271_0_gram34_run0 0 0 3 11 (-95949799930114) true = box12271_0_gram34_right := by decide +kernel

private def box12271_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram34_left.bind (run row12271Orientation.signs 19 0x312021b932b882b5b28591a4a9b3a1838170b130b310b210a3b782b587b370b3b083b230b130))).map Grid.toRows)
private def box12271_0_gram35_run0 : Option (Grid 12) := box12271_0_gram35_run0Rows.map Grid.ofRows
private theorem box12271_0_gram35_run0_eq : (box12271_0_gram34_left.bind (run row12271Orientation.signs 19 0x312021b932b882b5b28591a4a9b3a1838170b130b310b210a3b782b587b370b3b083b230b130)) = box12271_0_gram35_run0 := by decide +kernel

private theorem box12271_0_gram35_run : box12271_0_gram34_left.bind (run row12271Orientation.signs 19 0x312021b932b882b5b28591a4a9b3a1838170b130b310b210a3b782b587b370b3b083b230b130) = box12271_0_gram35_run0 :=
  box12271_0_gram35_run0_eq

def box12271_0_gram35 : Tree 12 := .close 19 0x312021b932b882b5b28591a4a9b3a1838170b130b310b210a3b782b587b370b3b083b230b130
private theorem box12271_0_gram35_checked : box12271_0_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box12271_0_gram35_run (by decide +kernel)

private def box12271_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_0_gram34_right.bind (run row12271Orientation.signs 13 0x9071903191a4a9839783a183817070b997b893b8a37587b3a5b3))).map Grid.toRows)
private def box12271_0_gram36_run0 : Option (Grid 12) := box12271_0_gram36_run0Rows.map Grid.ofRows
private theorem box12271_0_gram36_run0_eq : (box12271_0_gram34_right.bind (run row12271Orientation.signs 13 0x9071903191a4a9839783a183817070b997b893b8a37587b3a5b3)) = box12271_0_gram36_run0 := by decide +kernel

private theorem box12271_0_gram36_run : box12271_0_gram34_right.bind (run row12271Orientation.signs 13 0x9071903191a4a9839783a183817070b997b893b8a37587b3a5b3) = box12271_0_gram36_run0 :=
  box12271_0_gram36_run0_eq

def box12271_0_gram36 : Tree 12 := .close 13 0x9071903191a4a9839783a183817070b997b893b8a37587b3a5b3
private theorem box12271_0_gram36_checked : box12271_0_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_0_gram36_run (by decide +kernel)

def box12271_0_gram34 : Tree 12 := .split 5 0x93b893b7b31090b8b120 3 11 (-95949799930114) box12271_0_gram35 box12271_0_gram36
private theorem box12271_0_gram34_checked : box12271_0_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram34_run box12271_0_gram34_left_eq box12271_0_gram34_right_eq box12271_0_gram35_checked box12271_0_gram36_checked

def box12271_0_gram12 : Tree 12 := .split 0 0x0 0 11 (106615488092422) box12271_0_gram13 box12271_0_gram34
private theorem box12271_0_gram12_checked : box12271_0_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_0_gram12_run box12271_0_gram12_left_eq box12271_0_gram12_right_eq box12271_0_gram13_checked box12271_0_gram34_checked

def box12271_0_gram0 : Tree 12 := .split 15 0x82b5b285321082b5b2852130321082b5b28521303210b3a882b5b2852130 0 11 (9073657139398) box12271_0_gram1 box12271_0_gram12
private theorem box12271_0_gram0_checked : box12271_0_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_0_start = true :=
  Tree.checkToFrom_split_eq box12271_0_gram0_run box12271_0_gram0_left_eq box12271_0_gram0_right_eq box12271_0_gram1_checked box12271_0_gram12_checked

def box12271_0 : CoherenceTree 12 := .box box12271_0_gram0

theorem box12271_0_checked : box12271_0.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12271_0_gram0)
    box12271_0_start_eq box12271_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
