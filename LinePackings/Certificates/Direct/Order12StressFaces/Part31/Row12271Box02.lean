module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12271_2_start : Option (Grid 12) := box12271_2_startRows.map Grid.ofRows
private theorem box12271_2_start_eq : (some (angleStart row12271Pattern row12271Cuts (204526754952379, 204896190859312))) = box12271_2_start := by decide +kernel

private def box12271_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_start.bind (run row12271Orientation.signs 15 0xb285321082b5b285213082b5b285321082b5b2852130321082b5b285b3a8))).map Grid.toRows)
private def box12271_2_gram0_run0 : Option (Grid 12) := box12271_2_gram0_run0Rows.map Grid.ofRows
private theorem box12271_2_gram0_run0_eq : (box12271_2_start.bind (run row12271Orientation.signs 15 0xb285321082b5b285213082b5b285321082b5b2852130321082b5b285b3a8)) = box12271_2_gram0_run0 := by decide +kernel

private theorem box12271_2_gram0_run : box12271_2_start.bind (run row12271Orientation.signs 15 0xb285321082b5b285213082b5b285321082b5b2852130321082b5b285b3a8) = box12271_2_gram0_run0 :=
  box12271_2_gram0_run0_eq

private def box12271_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram0_run0 0 0 0 11 (10661307537108) false).map Grid.toRows)
private def box12271_2_gram0_left : Option (Grid 12) := box12271_2_gram0_leftRows.map Grid.ofRows
private theorem box12271_2_gram0_left_eq : splitChild? row12271Orientation.signs box12271_2_gram0_run0 0 0 0 11 (10661307537108) false = box12271_2_gram0_left := by decide +kernel

private def box12271_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram0_run0 0 0 0 11 (10661307537108) true).map Grid.toRows)
private def box12271_2_gram0_right : Option (Grid 12) := box12271_2_gram0_rightRows.map Grid.ofRows
private theorem box12271_2_gram0_right_eq : splitChild? row12271Orientation.signs box12271_2_gram0_run0 0 0 0 11 (10661307537108) true = box12271_2_gram0_right := by decide +kernel

private def box12271_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram0_left.bind (run row12271Orientation.signs 1 0x50b2))).map Grid.toRows)
private def box12271_2_gram1_run0 : Option (Grid 12) := box12271_2_gram1_run0Rows.map Grid.ofRows
private theorem box12271_2_gram1_run0_eq : (box12271_2_gram0_left.bind (run row12271Orientation.signs 1 0x50b2)) = box12271_2_gram1_run0 := by decide +kernel

private theorem box12271_2_gram1_run : box12271_2_gram0_left.bind (run row12271Orientation.signs 1 0x50b2) = box12271_2_gram1_run0 :=
  box12271_2_gram1_run0_eq

private def box12271_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram1_run0 0 0 0 11 (-86456134123994) false).map Grid.toRows)
private def box12271_2_gram1_left : Option (Grid 12) := box12271_2_gram1_leftRows.map Grid.ofRows
private theorem box12271_2_gram1_left_eq : splitChild? row12271Orientation.signs box12271_2_gram1_run0 0 0 0 11 (-86456134123994) false = box12271_2_gram1_left := by decide +kernel

private def box12271_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram1_run0 0 0 0 11 (-86456134123994) true).map Grid.toRows)
private def box12271_2_gram1_right : Option (Grid 12) := box12271_2_gram1_rightRows.map Grid.ofRows
private theorem box12271_2_gram1_right_eq : splitChild? row12271Orientation.signs box12271_2_gram1_run0 0 0 0 11 (-86456134123994) true = box12271_2_gram1_right := by decide +kernel

private def box12271_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram1_left.bind (run row12271Orientation.signs 1 0xb380))).map Grid.toRows)
private def box12271_2_gram2_run0 : Option (Grid 12) := box12271_2_gram2_run0Rows.map Grid.ofRows
private theorem box12271_2_gram2_run0_eq : (box12271_2_gram1_left.bind (run row12271Orientation.signs 1 0xb380)) = box12271_2_gram2_run0 := by decide +kernel

private theorem box12271_2_gram2_run : box12271_2_gram1_left.bind (run row12271Orientation.signs 1 0xb380) = box12271_2_gram2_run0 :=
  box12271_2_gram2_run0_eq

private def box12271_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram2_run0 0 0 3 11 (-142442276020727) false).map Grid.toRows)
private def box12271_2_gram2_left : Option (Grid 12) := box12271_2_gram2_leftRows.map Grid.ofRows
private theorem box12271_2_gram2_left_eq : splitChild? row12271Orientation.signs box12271_2_gram2_run0 0 0 3 11 (-142442276020727) false = box12271_2_gram2_left := by decide +kernel

private def box12271_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram2_run0 0 0 3 11 (-142442276020727) true).map Grid.toRows)
private def box12271_2_gram2_right : Option (Grid 12) := box12271_2_gram2_rightRows.map Grid.ofRows
private theorem box12271_2_gram2_right_eq : splitChild? row12271Orientation.signs box12271_2_gram2_run0 0 0 3 11 (-142442276020727) true = box12271_2_gram2_right := by decide +kernel

private def box12271_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram2_left.bind (run row12271Orientation.signs 4 0xb13087b3b183b073))).map Grid.toRows)
private def box12271_2_gram3_run0 : Option (Grid 12) := box12271_2_gram3_run0Rows.map Grid.ofRows
private theorem box12271_2_gram3_run0_eq : (box12271_2_gram2_left.bind (run row12271Orientation.signs 4 0xb13087b3b183b073)) = box12271_2_gram3_run0 := by decide +kernel

private theorem box12271_2_gram3_run : box12271_2_gram2_left.bind (run row12271Orientation.signs 4 0xb13087b3b183b073) = box12271_2_gram3_run0 :=
  box12271_2_gram3_run0_eq

private def box12271_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram3_run0 0 0 0 11 (-122569888458396) false).map Grid.toRows)
private def box12271_2_gram3_left : Option (Grid 12) := box12271_2_gram3_leftRows.map Grid.ofRows
private theorem box12271_2_gram3_left_eq : splitChild? row12271Orientation.signs box12271_2_gram3_run0 0 0 0 11 (-122569888458396) false = box12271_2_gram3_left := by decide +kernel

private def box12271_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram3_run0 0 0 0 11 (-122569888458396) true).map Grid.toRows)
private def box12271_2_gram3_right : Option (Grid 12) := box12271_2_gram3_rightRows.map Grid.ofRows
private theorem box12271_2_gram3_right_eq : splitChild? row12271Orientation.signs box12271_2_gram3_run0 0 0 0 11 (-122569888458396) true = box12271_2_gram3_right := by decide +kernel

private def box12271_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210))).map Grid.toRows)
private def box12271_2_gram4_run0 : Option (Grid 12) := box12271_2_gram4_run0Rows.map Grid.ofRows
private theorem box12271_2_gram4_run0_eq : (box12271_2_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210)) = box12271_2_gram4_run0 := by decide +kernel

private theorem box12271_2_gram4_run : box12271_2_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210) = box12271_2_gram4_run0 :=
  box12271_2_gram4_run0_eq

def box12271_2_gram4 : Tree 12 := .close 4 0xb073705350b2b210
private theorem box12271_2_gram4_checked : box12271_2_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram4_run (by decide +kernel)

private def box12271_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130))).map Grid.toRows)
private def box12271_2_gram5_run0 : Option (Grid 12) := box12271_2_gram5_run0Rows.map Grid.ofRows
private theorem box12271_2_gram5_run0_eq : (box12271_2_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130)) = box12271_2_gram5_run0 := by decide +kernel

private theorem box12271_2_gram5_run : box12271_2_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130) = box12271_2_gram5_run0 :=
  box12271_2_gram5_run0_eq

private def box12271_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram5_run0 0 0 3 11 (-173669233440020) false).map Grid.toRows)
private def box12271_2_gram5_left : Option (Grid 12) := box12271_2_gram5_leftRows.map Grid.ofRows
private theorem box12271_2_gram5_left_eq : splitChild? row12271Orientation.signs box12271_2_gram5_run0 0 0 3 11 (-173669233440020) false = box12271_2_gram5_left := by decide +kernel

private def box12271_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram5_run0 0 0 3 11 (-173669233440020) true).map Grid.toRows)
private def box12271_2_gram5_right : Option (Grid 12) := box12271_2_gram5_rightRows.map Grid.ofRows
private theorem box12271_2_gram5_right_eq : splitChild? row12271Orientation.signs box12271_2_gram5_run0 0 0 3 11 (-173669233440020) true = box12271_2_gram5_right := by decide +kernel

private def box12271_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3))).map Grid.toRows)
private def box12271_2_gram6_run0 : Option (Grid 12) := box12271_2_gram6_run0Rows.map Grid.ofRows
private theorem box12271_2_gram6_run0_eq : (box12271_2_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3)) = box12271_2_gram6_run0 := by decide +kernel

private theorem box12271_2_gram6_run : box12271_2_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3) = box12271_2_gram6_run0 :=
  box12271_2_gram6_run0_eq

def box12271_2_gram6 : Tree 12 := .close 3 0xb073708587b3
private theorem box12271_2_gram6_checked : box12271_2_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram6_run (by decide +kernel)

private def box12271_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram5_right.bind (run row12271Orientation.signs 4 0xb073708181b0b130))).map Grid.toRows)
private def box12271_2_gram7_run0 : Option (Grid 12) := box12271_2_gram7_run0Rows.map Grid.ofRows
private theorem box12271_2_gram7_run0_eq : (box12271_2_gram5_right.bind (run row12271Orientation.signs 4 0xb073708181b0b130)) = box12271_2_gram7_run0 := by decide +kernel

private theorem box12271_2_gram7_run : box12271_2_gram5_right.bind (run row12271Orientation.signs 4 0xb073708181b0b130) = box12271_2_gram7_run0 :=
  box12271_2_gram7_run0_eq

def box12271_2_gram7 : Tree 12 := .close 4 0xb073708181b0b130
private theorem box12271_2_gram7_checked : box12271_2_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram7_run (by decide +kernel)

def box12271_2_gram5 : Tree 12 := .split 3 0x50b2b210b130 3 11 (-173669233440020) box12271_2_gram6 box12271_2_gram7
private theorem box12271_2_gram5_checked : box12271_2_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram5_run box12271_2_gram5_left_eq box12271_2_gram5_right_eq box12271_2_gram6_checked box12271_2_gram7_checked

def box12271_2_gram3 : Tree 12 := .split 4 0xb13087b3b183b073 0 11 (-122569888458396) box12271_2_gram4 box12271_2_gram5
private theorem box12271_2_gram3_checked : box12271_2_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram3_run box12271_2_gram3_left_eq box12271_2_gram3_right_eq box12271_2_gram4_checked box12271_2_gram5_checked

private def box12271_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram2_right.bind (run row12271Orientation.signs 17 0xa073a053705350b2b21053b8a3b7a0b5a5b350b2b380b13053b850b8a3b7b173b073))).map Grid.toRows)
private def box12271_2_gram8_run0 : Option (Grid 12) := box12271_2_gram8_run0Rows.map Grid.ofRows
private theorem box12271_2_gram8_run0_eq : (box12271_2_gram2_right.bind (run row12271Orientation.signs 17 0xa073a053705350b2b21053b8a3b7a0b5a5b350b2b380b13053b850b8a3b7b173b073)) = box12271_2_gram8_run0 := by decide +kernel

private theorem box12271_2_gram8_run : box12271_2_gram2_right.bind (run row12271Orientation.signs 17 0xa073a053705350b2b21053b8a3b7a0b5a5b350b2b380b13053b850b8a3b7b173b073) = box12271_2_gram8_run0 :=
  box12271_2_gram8_run0_eq

def box12271_2_gram8 : Tree 12 := .close 17 0xa073a053705350b2b21053b8a3b7a0b5a5b350b2b380b13053b850b8a3b7b173b073
private theorem box12271_2_gram8_checked : box12271_2_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram8_run (by decide +kernel)

def box12271_2_gram2 : Tree 12 := .split 1 0xb380 3 11 (-142442276020727) box12271_2_gram3 box12271_2_gram8
private theorem box12271_2_gram2_checked : box12271_2_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram2_run box12271_2_gram2_left_eq box12271_2_gram2_right_eq box12271_2_gram3_checked box12271_2_gram8_checked

private def box12271_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram1_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_2_gram9_run0 : Option (Grid 12) := box12271_2_gram9_run0Rows.map Grid.ofRows
private theorem box12271_2_gram9_run0_eq : (box12271_2_gram1_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_2_gram9_run0 := by decide +kernel

private theorem box12271_2_gram9_run : box12271_2_gram1_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_2_gram9_run0 :=
  box12271_2_gram9_run0_eq

private def box12271_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram9_run0 0 0 3 11 (-125560671960010) false).map Grid.toRows)
private def box12271_2_gram9_left : Option (Grid 12) := box12271_2_gram9_leftRows.map Grid.ofRows
private theorem box12271_2_gram9_left_eq : splitChild? row12271Orientation.signs box12271_2_gram9_run0 0 0 3 11 (-125560671960010) false = box12271_2_gram9_left := by decide +kernel

private def box12271_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram9_run0 0 0 3 11 (-125560671960010) true).map Grid.toRows)
private def box12271_2_gram9_right : Option (Grid 12) := box12271_2_gram9_rightRows.map Grid.ofRows
private theorem box12271_2_gram9_right_eq : splitChild? row12271Orientation.signs box12271_2_gram9_run0 0 0 3 11 (-125560671960010) true = box12271_2_gram9_right := by decide +kernel

private def box12271_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram9_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_2_gram10_run0 : Option (Grid 12) := box12271_2_gram10_run0Rows.map Grid.ofRows
private theorem box12271_2_gram10_run0_eq : (box12271_2_gram9_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_2_gram10_run0 := by decide +kernel

private theorem box12271_2_gram10_run : box12271_2_gram9_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_2_gram10_run0 :=
  box12271_2_gram10_run0_eq

private def box12271_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram10_run0 0 0 0 11 (-37897413293443) false).map Grid.toRows)
private def box12271_2_gram10_left : Option (Grid 12) := box12271_2_gram10_leftRows.map Grid.ofRows
private theorem box12271_2_gram10_left_eq : splitChild? row12271Orientation.signs box12271_2_gram10_run0 0 0 0 11 (-37897413293443) false = box12271_2_gram10_left := by decide +kernel

private def box12271_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram10_run0 0 0 0 11 (-37897413293443) true).map Grid.toRows)
private def box12271_2_gram10_right : Option (Grid 12) := box12271_2_gram10_rightRows.map Grid.ofRows
private theorem box12271_2_gram10_right_eq : splitChild? row12271Orientation.signs box12271_2_gram10_run0 0 0 0 11 (-37897413293443) true = box12271_2_gram10_right := by decide +kernel

private def box12271_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b250b8))).map Grid.toRows)
private def box12271_2_gram11_run0 : Option (Grid 12) := box12271_2_gram11_run0Rows.map Grid.ofRows
private theorem box12271_2_gram11_run0_eq : (box12271_2_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b250b8)) = box12271_2_gram11_run0 := by decide +kernel

private theorem box12271_2_gram11_run : box12271_2_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b250b8) = box12271_2_gram11_run0 :=
  box12271_2_gram11_run0_eq

private def box12271_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram11_run0 0 0 3 11 (-165228431409661) false).map Grid.toRows)
private def box12271_2_gram11_left : Option (Grid 12) := box12271_2_gram11_leftRows.map Grid.ofRows
private theorem box12271_2_gram11_left_eq : splitChild? row12271Orientation.signs box12271_2_gram11_run0 0 0 3 11 (-165228431409661) false = box12271_2_gram11_left := by decide +kernel

private def box12271_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram11_run0 0 0 3 11 (-165228431409661) true).map Grid.toRows)
private def box12271_2_gram11_right : Option (Grid 12) := box12271_2_gram11_rightRows.map Grid.ofRows
private theorem box12271_2_gram11_right_eq : splitChild? row12271Orientation.signs box12271_2_gram11_run0 0 0 3 11 (-165228431409661) true = box12271_2_gram11_right := by decide +kernel

private def box12271_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram11_left.bind (run row12271Orientation.signs 18 0xb05250b880b580a3a073705350b2b052b250a087a0b370b3b073507353b870b8a3b787b3))).map Grid.toRows)
private def box12271_2_gram12_run0 : Option (Grid 12) := box12271_2_gram12_run0Rows.map Grid.ofRows
private theorem box12271_2_gram12_run0_eq : (box12271_2_gram11_left.bind (run row12271Orientation.signs 18 0xb05250b880b580a3a073705350b2b052b250a087a0b370b3b073507353b870b8a3b787b3)) = box12271_2_gram12_run0 := by decide +kernel

private theorem box12271_2_gram12_run : box12271_2_gram11_left.bind (run row12271Orientation.signs 18 0xb05250b880b580a3a073705350b2b052b250a087a0b370b3b073507353b870b8a3b787b3) = box12271_2_gram12_run0 :=
  box12271_2_gram12_run0_eq

def box12271_2_gram12 : Tree 12 := .close 18 0xb05250b880b580a3a073705350b2b052b250a087a0b370b3b073507353b870b8a3b787b3
private theorem box12271_2_gram12_checked : box12271_2_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram12_run (by decide +kernel)

private def box12271_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram11_right.bind (run row12271Orientation.signs 12 0xb08787b580b5b0738073507387537053753053b870b887b3))).map Grid.toRows)
private def box12271_2_gram13_run0 : Option (Grid 12) := box12271_2_gram13_run0Rows.map Grid.ofRows
private theorem box12271_2_gram13_run0_eq : (box12271_2_gram11_right.bind (run row12271Orientation.signs 12 0xb08787b580b5b0738073507387537053753053b870b887b3)) = box12271_2_gram13_run0 := by decide +kernel

private theorem box12271_2_gram13_run : box12271_2_gram11_right.bind (run row12271Orientation.signs 12 0xb08787b580b5b0738073507387537053753053b870b887b3) = box12271_2_gram13_run0 :=
  box12271_2_gram13_run0_eq

def box12271_2_gram13 : Tree 12 := .close 12 0xb08787b580b5b0738073507387537053753053b870b887b3
private theorem box12271_2_gram13_checked : box12271_2_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram13_run (by decide +kernel)

def box12271_2_gram11 : Tree 12 := .split 6 0x50b2b25050b2b25050b250b8 3 11 (-165228431409661) box12271_2_gram12 box12271_2_gram13
private theorem box12271_2_gram11_checked : box12271_2_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram11_run box12271_2_gram11_left_eq box12271_2_gram11_right_eq box12271_2_gram12_checked box12271_2_gram13_checked

private def box12271_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram10_right.bind (run row12271Orientation.signs 28 0xb17661b2b19292b1b9212130b1206120321032b892b682b5b28591b260b282b02130b12032b892b682b5b28582b0b25050b882b5b250b130))).map Grid.toRows)
private def box12271_2_gram14_run0 : Option (Grid 12) := box12271_2_gram14_run0Rows.map Grid.ofRows
private theorem box12271_2_gram14_run0_eq : (box12271_2_gram10_right.bind (run row12271Orientation.signs 28 0xb17661b2b19292b1b9212130b1206120321032b892b682b5b28591b260b282b02130b12032b892b682b5b28582b0b25050b882b5b250b130)) = box12271_2_gram14_run0 := by decide +kernel

private theorem box12271_2_gram14_run : box12271_2_gram10_right.bind (run row12271Orientation.signs 28 0xb17661b2b19292b1b9212130b1206120321032b892b682b5b28591b260b282b02130b12032b892b682b5b28582b0b25050b882b5b250b130) = box12271_2_gram14_run0 :=
  box12271_2_gram14_run0_eq

def box12271_2_gram14 : Tree 12 := .close 28 0xb17661b2b19292b1b9212130b1206120321032b892b682b5b28591b260b282b02130b12032b892b682b5b28582b0b25050b882b5b250b130
private theorem box12271_2_gram14_checked : box12271_2_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram14_run (by decide +kernel)

def box12271_2_gram10 : Tree 12 := .split 1 0x8753 0 11 (-37897413293443) box12271_2_gram11 box12271_2_gram14
private theorem box12271_2_gram10_checked : box12271_2_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram10_run box12271_2_gram10_left_eq box12271_2_gram10_right_eq box12271_2_gram11_checked box12271_2_gram14_checked

private def box12271_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram9_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3))).map Grid.toRows)
private def box12271_2_gram15_run0 : Option (Grid 12) := box12271_2_gram15_run0Rows.map Grid.ofRows
private theorem box12271_2_gram15_run0_eq : (box12271_2_gram9_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3)) = box12271_2_gram15_run0 := by decide +kernel

private theorem box12271_2_gram15_run : box12271_2_gram9_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3) = box12271_2_gram15_run0 :=
  box12271_2_gram15_run0_eq

def box12271_2_gram15 : Tree 12 := .close 12 0x607370535062605260b365736073507363b870b863b787b3
private theorem box12271_2_gram15_checked : box12271_2_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram15_run (by decide +kernel)

def box12271_2_gram9 : Tree 12 := .split 1 0x50b8 3 11 (-125560671960010) box12271_2_gram10 box12271_2_gram15
private theorem box12271_2_gram9_checked : box12271_2_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram9_run box12271_2_gram9_left_eq box12271_2_gram9_right_eq box12271_2_gram10_checked box12271_2_gram15_checked

def box12271_2_gram1 : Tree 12 := .split 1 0x50b2 0 11 (-86456134123994) box12271_2_gram2 box12271_2_gram9
private theorem box12271_2_gram1_checked : box12271_2_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram1_run box12271_2_gram1_left_eq box12271_2_gram1_right_eq box12271_2_gram2_checked box12271_2_gram9_checked

private def box12271_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_2_gram16_run0 : Option (Grid 12) := box12271_2_gram16_run0Rows.map Grid.ofRows
private theorem box12271_2_gram16_run0_eq : (box12271_2_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_2_gram16_run0 := by decide +kernel

private theorem box12271_2_gram16_run : box12271_2_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_2_gram16_run0 :=
  box12271_2_gram16_run0_eq

private def box12271_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram16_run0 0 0 0 11 (107778749198210) false).map Grid.toRows)
private def box12271_2_gram16_left : Option (Grid 12) := box12271_2_gram16_leftRows.map Grid.ofRows
private theorem box12271_2_gram16_left_eq : splitChild? row12271Orientation.signs box12271_2_gram16_run0 0 0 0 11 (107778749198210) false = box12271_2_gram16_left := by decide +kernel

private def box12271_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram16_run0 0 0 0 11 (107778749198210) true).map Grid.toRows)
private def box12271_2_gram16_right : Option (Grid 12) := box12271_2_gram16_rightRows.map Grid.ofRows
private theorem box12271_2_gram16_right_eq : splitChild? row12271Orientation.signs box12271_2_gram16_run0 0 0 0 11 (107778749198210) true = box12271_2_gram16_right := by decide +kernel

private theorem box12271_2_gram17_run : box12271_2_gram16_left.bind (run row12271Orientation.signs 0 0x0) = box12271_2_gram16_left :=
  run_from_zero row12271Orientation.signs 0 box12271_2_gram16_left

private def box12271_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram16_left 0 0 3 11 (-125560671960010) false).map Grid.toRows)
private def box12271_2_gram17_left : Option (Grid 12) := box12271_2_gram17_leftRows.map Grid.ofRows
private theorem box12271_2_gram17_left_eq : splitChild? row12271Orientation.signs box12271_2_gram16_left 0 0 3 11 (-125560671960010) false = box12271_2_gram17_left := by decide +kernel

private def box12271_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram16_left 0 0 3 11 (-125560671960010) true).map Grid.toRows)
private def box12271_2_gram17_right : Option (Grid 12) := box12271_2_gram17_rightRows.map Grid.ofRows
private theorem box12271_2_gram17_right_eq : splitChild? row12271Orientation.signs box12271_2_gram16_left 0 0 3 11 (-125560671960010) true = box12271_2_gram17_right := by decide +kernel

private theorem box12271_2_gram18_run : box12271_2_gram17_left.bind (run row12271Orientation.signs 0 0x0) = box12271_2_gram17_left :=
  run_from_zero row12271Orientation.signs 0 box12271_2_gram17_left

private def box12271_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram17_left 0 0 0 11 (59220028367659) false).map Grid.toRows)
private def box12271_2_gram18_left : Option (Grid 12) := box12271_2_gram18_leftRows.map Grid.ofRows
private theorem box12271_2_gram18_left_eq : splitChild? row12271Orientation.signs box12271_2_gram17_left 0 0 0 11 (59220028367659) false = box12271_2_gram18_left := by decide +kernel

private def box12271_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram17_left 0 0 0 11 (59220028367659) true).map Grid.toRows)
private def box12271_2_gram18_right : Option (Grid 12) := box12271_2_gram18_rightRows.map Grid.ofRows
private theorem box12271_2_gram18_right_eq : splitChild? row12271Orientation.signs box12271_2_gram17_left 0 0 0 11 (59220028367659) true = box12271_2_gram18_right := by decide +kernel

private def box12271_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram18_left.bind (run row12271Orientation.signs 1 0x50b2))).map Grid.toRows)
private def box12271_2_gram19_run0 : Option (Grid 12) := box12271_2_gram19_run0Rows.map Grid.ofRows
private theorem box12271_2_gram19_run0_eq : (box12271_2_gram18_left.bind (run row12271Orientation.signs 1 0x50b2)) = box12271_2_gram19_run0 := by decide +kernel

private theorem box12271_2_gram19_run : box12271_2_gram18_left.bind (run row12271Orientation.signs 1 0x50b2) = box12271_2_gram19_run0 :=
  box12271_2_gram19_run0_eq

private def box12271_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram19_run0 0 0 3 11 (-165228431409661) false).map Grid.toRows)
private def box12271_2_gram19_left : Option (Grid 12) := box12271_2_gram19_leftRows.map Grid.ofRows
private theorem box12271_2_gram19_left_eq : splitChild? row12271Orientation.signs box12271_2_gram19_run0 0 0 3 11 (-165228431409661) false = box12271_2_gram19_left := by decide +kernel

private def box12271_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram19_run0 0 0 3 11 (-165228431409661) true).map Grid.toRows)
private def box12271_2_gram19_right : Option (Grid 12) := box12271_2_gram19_rightRows.map Grid.ofRows
private theorem box12271_2_gram19_right_eq : splitChild? row12271Orientation.signs box12271_2_gram19_run0 0 0 3 11 (-165228431409661) true = box12271_2_gram19_right := by decide +kernel

private def box12271_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram19_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3))).map Grid.toRows)
private def box12271_2_gram20_run0 : Option (Grid 12) := box12271_2_gram20_run0Rows.map Grid.ofRows
private theorem box12271_2_gram20_run0_eq : (box12271_2_gram19_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3)) = box12271_2_gram20_run0 := by decide +kernel

private theorem box12271_2_gram20_run : box12271_2_gram19_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3) = box12271_2_gram20_run0 :=
  box12271_2_gram20_run0_eq

private def box12271_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram20_run0 0 0 0 11 (34940667952383) false).map Grid.toRows)
private def box12271_2_gram20_left : Option (Grid 12) := box12271_2_gram20_leftRows.map Grid.ofRows
private theorem box12271_2_gram20_left_eq : splitChild? row12271Orientation.signs box12271_2_gram20_run0 0 0 0 11 (34940667952383) false = box12271_2_gram20_left := by decide +kernel

private def box12271_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram20_run0 0 0 0 11 (34940667952383) true).map Grid.toRows)
private def box12271_2_gram20_right : Option (Grid 12) := box12271_2_gram20_rightRows.map Grid.ofRows
private theorem box12271_2_gram20_right_eq : splitChild? row12271Orientation.signs box12271_2_gram20_run0 0 0 0 11 (34940667952383) true = box12271_2_gram20_right := by decide +kernel

private def box12271_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram20_left.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b285b1a491a4a18382b081b021b0b25050b8b18350b281b0b130))).map Grid.toRows)
private def box12271_2_gram21_run0 : Option (Grid 12) := box12271_2_gram21_run0Rows.map Grid.ofRows
private theorem box12271_2_gram21_run0_eq : (box12271_2_gram20_left.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b285b1a491a4a18382b081b021b0b25050b8b18350b281b0b130)) = box12271_2_gram21_run0 := by decide +kernel

private theorem box12271_2_gram21_run : box12271_2_gram20_left.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b285b1a491a4a18382b081b021b0b25050b8b18350b281b0b130) = box12271_2_gram21_run0 :=
  box12271_2_gram21_run0_eq

def box12271_2_gram21 : Tree 12 := .close 18 0x321021b932b892b682b5b285b1a491a4a18382b081b021b0b25050b8b18350b281b0b130
private theorem box12271_2_gram21_checked : box12271_2_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram21_run (by decide +kernel)

private def box12271_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram20_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130))).map Grid.toRows)
private def box12271_2_gram22_run0 : Option (Grid 12) := box12271_2_gram22_run0Rows.map Grid.ofRows
private theorem box12271_2_gram22_run0_eq : (box12271_2_gram20_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130)) = box12271_2_gram22_run0 := by decide +kernel

private theorem box12271_2_gram22_run : box12271_2_gram20_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130) = box12271_2_gram22_run0 :=
  box12271_2_gram22_run0_eq

def box12271_2_gram22 : Tree 12 := .close 6 0x10b3b052b21050b821b0b130
private theorem box12271_2_gram22_checked : box12271_2_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram22_run (by decide +kernel)

def box12271_2_gram20 : Tree 12 := .split 4 0xb1838173a3b787b3 0 11 (34940667952383) box12271_2_gram21 box12271_2_gram22
private theorem box12271_2_gram20_checked : box12271_2_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram20_run box12271_2_gram20_left_eq box12271_2_gram20_right_eq box12271_2_gram21_checked box12271_2_gram22_checked

private def box12271_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram19_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_2_gram23_run0 : Option (Grid 12) := box12271_2_gram23_run0Rows.map Grid.ofRows
private theorem box12271_2_gram23_run0_eq : (box12271_2_gram19_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3)) = box12271_2_gram23_run0 := by decide +kernel

private theorem box12271_2_gram23_run : box12271_2_gram19_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3) = box12271_2_gram23_run0 :=
  box12271_2_gram23_run0_eq

private def box12271_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram23_run0 0 0 0 11 (34940667952383) false).map Grid.toRows)
private def box12271_2_gram23_left : Option (Grid 12) := box12271_2_gram23_leftRows.map Grid.ofRows
private theorem box12271_2_gram23_left_eq : splitChild? row12271Orientation.signs box12271_2_gram23_run0 0 0 0 11 (34940667952383) false = box12271_2_gram23_left := by decide +kernel

private def box12271_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram23_run0 0 0 0 11 (34940667952383) true).map Grid.toRows)
private def box12271_2_gram23_right : Option (Grid 12) := box12271_2_gram23_rightRows.map Grid.ofRows
private theorem box12271_2_gram23_right_eq : splitChild? row12271Orientation.signs box12271_2_gram23_run0 0 0 0 11 (34940667952383) true = box12271_2_gram23_right := by decide +kernel

private def box12271_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram23_left.bind (run row12271Orientation.signs 23 0x321021b932b892b682b5b28591a4a983a18393b282b081b0b120321092b682b5b28582b021b0b25050b850b2b130))).map Grid.toRows)
private def box12271_2_gram24_run0 : Option (Grid 12) := box12271_2_gram24_run0Rows.map Grid.ofRows
private theorem box12271_2_gram24_run0_eq : (box12271_2_gram23_left.bind (run row12271Orientation.signs 23 0x321021b932b892b682b5b28591a4a983a18393b282b081b0b120321092b682b5b28582b021b0b25050b850b2b130)) = box12271_2_gram24_run0 := by decide +kernel

private theorem box12271_2_gram24_run : box12271_2_gram23_left.bind (run row12271Orientation.signs 23 0x321021b932b892b682b5b28591a4a983a18393b282b081b0b120321092b682b5b28582b021b0b25050b850b2b130) = box12271_2_gram24_run0 :=
  box12271_2_gram24_run0_eq

def box12271_2_gram24 : Tree 12 := .close 23 0x321021b932b892b682b5b28591a4a983a18393b282b081b0b120321092b682b5b28582b021b0b25050b850b2b130
private theorem box12271_2_gram24_checked : box12271_2_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram24_run (by decide +kernel)

private def box12271_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram23_right.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_2_gram25_run0 : Option (Grid 12) := box12271_2_gram25_run0Rows.map Grid.ofRows
private theorem box12271_2_gram25_run0_eq : (box12271_2_gram23_right.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_2_gram25_run0 := by decide +kernel

private theorem box12271_2_gram25_run : box12271_2_gram23_right.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_2_gram25_run0 :=
  box12271_2_gram25_run0_eq

private def box12271_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram25_run0 0 0 3 11 (-145394551684836) false).map Grid.toRows)
private def box12271_2_gram25_left : Option (Grid 12) := box12271_2_gram25_leftRows.map Grid.ofRows
private theorem box12271_2_gram25_left_eq : splitChild? row12271Orientation.signs box12271_2_gram25_run0 0 0 3 11 (-145394551684836) false = box12271_2_gram25_left := by decide +kernel

private def box12271_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram25_run0 0 0 3 11 (-145394551684836) true).map Grid.toRows)
private def box12271_2_gram25_right : Option (Grid 12) := box12271_2_gram25_rightRows.map Grid.ofRows
private theorem box12271_2_gram25_right_eq : splitChild? row12271Orientation.signs box12271_2_gram25_run0 0 0 3 11 (-145394551684836) true = box12271_2_gram25_right := by decide +kernel

private def box12271_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram25_left.bind (run row12271Orientation.signs 32 0x21b992b6b285b1a491a482a3a18391b292b1a2b081b021b0a8b7a2b582b5b285b1a491a482a3a183a083a573a273875372537251a2b051b08170321075b853b8a8b7a3b787b3a0b370b321b0b130))).map Grid.toRows)
private def box12271_2_gram26_run0 : Option (Grid 12) := box12271_2_gram26_run0Rows.map Grid.ofRows
private theorem box12271_2_gram26_run0_eq : (box12271_2_gram25_left.bind (run row12271Orientation.signs 32 0x21b992b6b285b1a491a482a3a18391b292b1a2b081b021b0a8b7a2b582b5b285b1a491a482a3a183a083a573a273875372537251a2b051b08170321075b853b8a8b7a3b787b3a0b370b321b0b130)) = box12271_2_gram26_run0 := by decide +kernel

private def box12271_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram26_run0.bind (run row12271Orientation.signs 7 0x21b992b6b285b1a491a482a3a183))).map Grid.toRows)
private def box12271_2_gram26_run32 : Option (Grid 12) := box12271_2_gram26_run32Rows.map Grid.ofRows
private theorem box12271_2_gram26_run32_eq : (box12271_2_gram26_run0.bind (run row12271Orientation.signs 7 0x21b992b6b285b1a491a482a3a183)) = box12271_2_gram26_run32 := by decide +kernel

private theorem box12271_2_gram26_run : box12271_2_gram25_left.bind (run row12271Orientation.signs 39 0x21b992b6b285b1a491a482a3a18391b292b1a2b081b021b0a8b7a2b582b5b285b1a491a482a3a183a083a573a273875372537251a2b051b08170321075b853b8a8b7a3b787b3a0b370b321b0b130) = box12271_2_gram26_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0x21b992b6b285b1a491a482a3a18391b292b1a2b081b021b0a8b7a2b582b5b285b1a491a482a3a183a083a573a273875372537251a2b051b08170321075b853b8a8b7a3b787b3a0b370b321b0b130 box12271_2_gram26_run0_eq (box12271_2_gram26_run32_eq)

def box12271_2_gram26 : Tree 12 := .close 39 0x21b992b6b285b1a491a482a3a18391b292b1a2b081b021b0a8b7a2b582b5b285b1a491a482a3a183a083a573a273875372537251a2b051b08170321075b853b8a8b7a3b787b3a0b370b321b0b130
private theorem box12271_2_gram26_checked : box12271_2_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram26_run (by decide +kernel)

private def box12271_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram25_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817393b863b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_2_gram27_run0 : Option (Grid 12) := box12271_2_gram27_run0Rows.map Grid.ofRows
private theorem box12271_2_gram27_run0_eq : (box12271_2_gram25_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817393b863b8a8b7a3b793b763b787b3)) = box12271_2_gram27_run0 := by decide +kernel

private theorem box12271_2_gram27_run : box12271_2_gram25_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817393b863b8a8b7a3b793b763b787b3) = box12271_2_gram27_run0 :=
  box12271_2_gram27_run0_eq

def box12271_2_gram27 : Tree 12 := .close 17 0xb096605290b1903191a4a983b183a1836573817393b863b8a8b7a3b793b763b787b3
private theorem box12271_2_gram27_checked : box12271_2_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram27_run (by decide +kernel)

def box12271_2_gram25 : Tree 12 := .split 3 0x512050b8b130 3 11 (-145394551684836) box12271_2_gram26 box12271_2_gram27
private theorem box12271_2_gram25_checked : box12271_2_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram25_run box12271_2_gram25_left_eq box12271_2_gram25_right_eq box12271_2_gram26_checked box12271_2_gram27_checked

def box12271_2_gram23 : Tree 12 := .split 6 0xb1838173875353b8a3b787b3 0 11 (34940667952383) box12271_2_gram24 box12271_2_gram25
private theorem box12271_2_gram23_checked : box12271_2_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram23_run box12271_2_gram23_left_eq box12271_2_gram23_right_eq box12271_2_gram24_checked box12271_2_gram25_checked

def box12271_2_gram19 : Tree 12 := .split 1 0x50b2 3 11 (-165228431409661) box12271_2_gram20 box12271_2_gram23
private theorem box12271_2_gram19_checked : box12271_2_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram19_run box12271_2_gram19_left_eq box12271_2_gram19_right_eq box12271_2_gram20_checked box12271_2_gram23_checked

private theorem box12271_2_gram28_run : box12271_2_gram18_right.bind (run row12271Orientation.signs 0 0x0) = box12271_2_gram18_right :=
  run_from_zero row12271Orientation.signs 0 box12271_2_gram18_right

private def box12271_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram18_right 0 0 3 11 (-157910373480550) false).map Grid.toRows)
private def box12271_2_gram28_left : Option (Grid 12) := box12271_2_gram28_leftRows.map Grid.ofRows
private theorem box12271_2_gram28_left_eq : splitChild? row12271Orientation.signs box12271_2_gram18_right 0 0 3 11 (-157910373480550) false = box12271_2_gram28_left := by decide +kernel

private def box12271_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram18_right 0 0 3 11 (-157910373480550) true).map Grid.toRows)
private def box12271_2_gram28_right : Option (Grid 12) := box12271_2_gram28_rightRows.map Grid.ofRows
private theorem box12271_2_gram28_right_eq : splitChild? row12271Orientation.signs box12271_2_gram18_right 0 0 3 11 (-157910373480550) true = box12271_2_gram28_right := by decide +kernel

private def box12271_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram28_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_2_gram29_run0 : Option (Grid 12) := box12271_2_gram29_run0Rows.map Grid.ofRows
private theorem box12271_2_gram29_run0_eq : (box12271_2_gram28_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_2_gram29_run0 := by decide +kernel

private theorem box12271_2_gram29_run : box12271_2_gram28_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_2_gram29_run0 :=
  box12271_2_gram29_run0_eq

def box12271_2_gram29 : Tree 12 := .close 1 0xb130
private theorem box12271_2_gram29_checked : box12271_2_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram29_run (by decide +kernel)

private def box12271_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram28_right.bind (run row12271Orientation.signs 14 0x75b863b8a0b3a18370838753817093b853b8a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_2_gram30_run0 : Option (Grid 12) := box12271_2_gram30_run0Rows.map Grid.ofRows
private theorem box12271_2_gram30_run0_eq : (box12271_2_gram28_right.bind (run row12271Orientation.signs 14 0x75b863b8a0b3a18370838753817093b853b8a3b793b763b787b370b3)) = box12271_2_gram30_run0 := by decide +kernel

private theorem box12271_2_gram30_run : box12271_2_gram28_right.bind (run row12271Orientation.signs 14 0x75b863b8a0b3a18370838753817093b853b8a3b793b763b787b370b3) = box12271_2_gram30_run0 :=
  box12271_2_gram30_run0_eq

private def box12271_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram30_run0 0 0 0 11 (83499388782934) false).map Grid.toRows)
private def box12271_2_gram30_left : Option (Grid 12) := box12271_2_gram30_leftRows.map Grid.ofRows
private theorem box12271_2_gram30_left_eq : splitChild? row12271Orientation.signs box12271_2_gram30_run0 0 0 0 11 (83499388782934) false = box12271_2_gram30_left := by decide +kernel

private def box12271_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram30_run0 0 0 0 11 (83499388782934) true).map Grid.toRows)
private def box12271_2_gram30_right : Option (Grid 12) := box12271_2_gram30_rightRows.map Grid.ofRows
private theorem box12271_2_gram30_right_eq : splitChild? row12271Orientation.signs box12271_2_gram30_run0 0 0 0 11 (83499388782934) true = box12271_2_gram30_right := by decide +kernel

private def box12271_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram30_left.bind (run row12271Orientation.signs 13 0x3210b28521b0b12082b5b28582b5b28582b55120b21050b8b130))).map Grid.toRows)
private def box12271_2_gram31_run0 : Option (Grid 12) := box12271_2_gram31_run0Rows.map Grid.ofRows
private theorem box12271_2_gram31_run0_eq : (box12271_2_gram30_left.bind (run row12271Orientation.signs 13 0x3210b28521b0b12082b5b28582b5b28582b55120b21050b8b130)) = box12271_2_gram31_run0 := by decide +kernel

private theorem box12271_2_gram31_run : box12271_2_gram30_left.bind (run row12271Orientation.signs 13 0x3210b28521b0b12082b5b28582b5b28582b55120b21050b8b130) = box12271_2_gram31_run0 :=
  box12271_2_gram31_run0_eq

private def box12271_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram31_run0 0 0 3 11 (-141735522720280) false).map Grid.toRows)
private def box12271_2_gram31_left : Option (Grid 12) := box12271_2_gram31_leftRows.map Grid.ofRows
private theorem box12271_2_gram31_left_eq : splitChild? row12271Orientation.signs box12271_2_gram31_run0 0 0 3 11 (-141735522720280) false = box12271_2_gram31_left := by decide +kernel

private def box12271_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram31_run0 0 0 3 11 (-141735522720280) true).map Grid.toRows)
private def box12271_2_gram31_right : Option (Grid 12) := box12271_2_gram31_rightRows.map Grid.ofRows
private theorem box12271_2_gram31_right_eq : splitChild? row12271Orientation.signs box12271_2_gram31_run0 0 0 3 11 (-141735522720280) true = box12271_2_gram31_right := by decide +kernel

private def box12271_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram31_left.bind (run row12271Orientation.signs 12 0x312032b882b5b28582a3a27372537251a2b032b051b0b230))).map Grid.toRows)
private def box12271_2_gram32_run0 : Option (Grid 12) := box12271_2_gram32_run0Rows.map Grid.ofRows
private theorem box12271_2_gram32_run0_eq : (box12271_2_gram31_left.bind (run row12271Orientation.signs 12 0x312032b882b5b28582a3a27372537251a2b032b051b0b230)) = box12271_2_gram32_run0 := by decide +kernel

private theorem box12271_2_gram32_run : box12271_2_gram31_left.bind (run row12271Orientation.signs 12 0x312032b882b5b28582a3a27372537251a2b032b051b0b230) = box12271_2_gram32_run0 :=
  box12271_2_gram32_run0_eq

def box12271_2_gram32 : Tree 12 := .close 12 0x312032b882b5b28582a3a27372537251a2b032b051b0b230
private theorem box12271_2_gram32_checked : box12271_2_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram32_run (by decide +kernel)

private def box12271_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram31_right.bind (run row12271Orientation.signs 24 0x10b990b6b196b1a491a4a1946194a983a183918361526052903151b0817093b8a8b7a3b793b791a4a9b387b365b370b3))).map Grid.toRows)
private def box12271_2_gram33_run0 : Option (Grid 12) := box12271_2_gram33_run0Rows.map Grid.ofRows
private theorem box12271_2_gram33_run0_eq : (box12271_2_gram31_right.bind (run row12271Orientation.signs 24 0x10b990b6b196b1a491a4a1946194a983a183918361526052903151b0817093b8a8b7a3b793b791a4a9b387b365b370b3)) = box12271_2_gram33_run0 := by decide +kernel

private theorem box12271_2_gram33_run : box12271_2_gram31_right.bind (run row12271Orientation.signs 24 0x10b990b6b196b1a491a4a1946194a983a183918361526052903151b0817093b8a8b7a3b793b791a4a9b387b365b370b3) = box12271_2_gram33_run0 :=
  box12271_2_gram33_run0_eq

def box12271_2_gram33 : Tree 12 := .close 24 0x10b990b6b196b1a491a4a1946194a983a183918361526052903151b0817093b8a8b7a3b793b791a4a9b387b365b370b3
private theorem box12271_2_gram33_checked : box12271_2_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram33_run (by decide +kernel)

def box12271_2_gram31 : Tree 12 := .split 13 0x3210b28521b0b12082b5b28582b5b28582b55120b21050b8b130 3 11 (-141735522720280) box12271_2_gram32 box12271_2_gram33
private theorem box12271_2_gram31_checked : box12271_2_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram31_run box12271_2_gram31_left_eq box12271_2_gram31_right_eq box12271_2_gram32_checked box12271_2_gram33_checked

private def box12271_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram30_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_2_gram34_run0 : Option (Grid 12) := box12271_2_gram34_run0Rows.map Grid.ofRows
private theorem box12271_2_gram34_run0_eq : (box12271_2_gram30_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_2_gram34_run0 := by decide +kernel

private theorem box12271_2_gram34_run : box12271_2_gram30_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_2_gram34_run0 :=
  box12271_2_gram34_run0_eq

def box12271_2_gram34 : Tree 12 := .close 1 0xb130
private theorem box12271_2_gram34_checked : box12271_2_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram34_run (by decide +kernel)

def box12271_2_gram30 : Tree 12 := .split 14 0x75b863b8a0b3a18370838753817093b853b8a3b793b763b787b370b3 0 11 (83499388782934) box12271_2_gram31 box12271_2_gram34
private theorem box12271_2_gram30_checked : box12271_2_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram30_run box12271_2_gram30_left_eq box12271_2_gram30_right_eq box12271_2_gram31_checked box12271_2_gram34_checked

def box12271_2_gram28 : Tree 12 := .split 0 0x0 3 11 (-157910373480550) box12271_2_gram29 box12271_2_gram30
private theorem box12271_2_gram28_checked : box12271_2_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram28_run box12271_2_gram28_left_eq box12271_2_gram28_right_eq box12271_2_gram29_checked box12271_2_gram30_checked

def box12271_2_gram18 : Tree 12 := .split 0 0x0 0 11 (59220028367659) box12271_2_gram19 box12271_2_gram28
private theorem box12271_2_gram18_checked : box12271_2_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram18_run box12271_2_gram18_left_eq box12271_2_gram18_right_eq box12271_2_gram19_checked box12271_2_gram28_checked

private def box12271_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram17_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7))).map Grid.toRows)
private def box12271_2_gram35_run0 : Option (Grid 12) := box12271_2_gram35_run0Rows.map Grid.ofRows
private theorem box12271_2_gram35_run0_eq : (box12271_2_gram17_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7)) = box12271_2_gram35_run0 := by decide +kernel

private theorem box12271_2_gram35_run : box12271_2_gram17_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7) = box12271_2_gram35_run0 :=
  box12271_2_gram35_run0_eq

private def box12271_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram35_run0 0 0 0 11 (59220028367659) false).map Grid.toRows)
private def box12271_2_gram35_left : Option (Grid 12) := box12271_2_gram35_leftRows.map Grid.ofRows
private theorem box12271_2_gram35_left_eq : splitChild? row12271Orientation.signs box12271_2_gram35_run0 0 0 0 11 (59220028367659) false = box12271_2_gram35_left := by decide +kernel

private def box12271_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram35_run0 0 0 0 11 (59220028367659) true).map Grid.toRows)
private def box12271_2_gram35_right : Option (Grid 12) := box12271_2_gram35_rightRows.map Grid.ofRows
private theorem box12271_2_gram35_right_eq : splitChild? row12271Orientation.signs box12271_2_gram35_run0 0 0 0 11 (59220028367659) true = box12271_2_gram35_right := by decide +kernel

private def box12271_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram35_left.bind (run row12271Orientation.signs 17 0x63b886b0605265b363b886b0605265b363b886b06052657363b886b0605250b850b2))).map Grid.toRows)
private def box12271_2_gram36_run0 : Option (Grid 12) := box12271_2_gram36_run0Rows.map Grid.ofRows
private theorem box12271_2_gram36_run0_eq : (box12271_2_gram35_left.bind (run row12271Orientation.signs 17 0x63b886b0605265b363b886b0605265b363b886b06052657363b886b0605250b850b2)) = box12271_2_gram36_run0 := by decide +kernel

private theorem box12271_2_gram36_run : box12271_2_gram35_left.bind (run row12271Orientation.signs 17 0x63b886b0605265b363b886b0605265b363b886b06052657363b886b0605250b850b2) = box12271_2_gram36_run0 :=
  box12271_2_gram36_run0_eq

private def box12271_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram36_run0 0 0 3 11 (-85892912510359) false).map Grid.toRows)
private def box12271_2_gram36_left : Option (Grid 12) := box12271_2_gram36_leftRows.map Grid.ofRows
private theorem box12271_2_gram36_left_eq : splitChild? row12271Orientation.signs box12271_2_gram36_run0 0 0 3 11 (-85892912510359) false = box12271_2_gram36_left := by decide +kernel

private def box12271_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram36_run0 0 0 3 11 (-85892912510359) true).map Grid.toRows)
private def box12271_2_gram36_right : Option (Grid 12) := box12271_2_gram36_rightRows.map Grid.ofRows
private theorem box12271_2_gram36_right_eq : splitChild? row12271Orientation.signs box12271_2_gram36_run0 0 0 3 11 (-85892912510359) true = box12271_2_gram36_right := by decide +kernel

private def box12271_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram36_left.bind (run row12271Orientation.signs 25 0x109881b7b196b1a491a4a194a1839183876381638063903186b063b06380613090b691a4a9b3a1736052a3b765a7a6b3a5b3))).map Grid.toRows)
private def box12271_2_gram37_run0 : Option (Grid 12) := box12271_2_gram37_run0Rows.map Grid.ofRows
private theorem box12271_2_gram37_run0_eq : (box12271_2_gram36_left.bind (run row12271Orientation.signs 25 0x109881b7b196b1a491a4a194a1839183876381638063903186b063b06380613090b691a4a9b3a1736052a3b765a7a6b3a5b3)) = box12271_2_gram37_run0 := by decide +kernel

private theorem box12271_2_gram37_run : box12271_2_gram36_left.bind (run row12271Orientation.signs 25 0x109881b7b196b1a491a4a194a1839183876381638063903186b063b06380613090b691a4a9b3a1736052a3b765a7a6b3a5b3) = box12271_2_gram37_run0 :=
  box12271_2_gram37_run0_eq

def box12271_2_gram37 : Tree 12 := .close 25 0x109881b7b196b1a491a4a194a1839183876381638063903186b063b06380613090b691a4a9b3a1736052a3b765a7a6b3a5b3
private theorem box12271_2_gram37_checked : box12271_2_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram37_run (by decide +kernel)

private def box12271_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram36_right.bind (run row12271Orientation.signs 1 0xb630))).map Grid.toRows)
private def box12271_2_gram38_run0 : Option (Grid 12) := box12271_2_gram38_run0Rows.map Grid.ofRows
private theorem box12271_2_gram38_run0_eq : (box12271_2_gram36_right.bind (run row12271Orientation.signs 1 0xb630)) = box12271_2_gram38_run0 := by decide +kernel

private theorem box12271_2_gram38_run : box12271_2_gram36_right.bind (run row12271Orientation.signs 1 0xb630) = box12271_2_gram38_run0 :=
  box12271_2_gram38_run0_eq

def box12271_2_gram38 : Tree 12 := .close 1 0xb630
private theorem box12271_2_gram38_checked : box12271_2_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram38_run (by decide +kernel)

def box12271_2_gram36 : Tree 12 := .split 17 0x63b886b0605265b363b886b0605265b363b886b06052657363b886b0605250b850b2 3 11 (-85892912510359) box12271_2_gram37 box12271_2_gram38
private theorem box12271_2_gram36_checked : box12271_2_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram36_run box12271_2_gram36_left_eq box12271_2_gram36_right_eq box12271_2_gram37_checked box12271_2_gram38_checked

private def box12271_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram35_right.bind (run row12271Orientation.signs 3 0x6052512050b8))).map Grid.toRows)
private def box12271_2_gram39_run0 : Option (Grid 12) := box12271_2_gram39_run0Rows.map Grid.ofRows
private theorem box12271_2_gram39_run0_eq : (box12271_2_gram35_right.bind (run row12271Orientation.signs 3 0x6052512050b8)) = box12271_2_gram39_run0 := by decide +kernel

private theorem box12271_2_gram39_run : box12271_2_gram35_right.bind (run row12271Orientation.signs 3 0x6052512050b8) = box12271_2_gram39_run0 :=
  box12271_2_gram39_run0_eq

private def box12271_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram39_run0 0 0 3 11 (-85892912510359) false).map Grid.toRows)
private def box12271_2_gram39_left : Option (Grid 12) := box12271_2_gram39_leftRows.map Grid.ofRows
private theorem box12271_2_gram39_left_eq : splitChild? row12271Orientation.signs box12271_2_gram39_run0 0 0 3 11 (-85892912510359) false = box12271_2_gram39_left := by decide +kernel

private def box12271_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram39_run0 0 0 3 11 (-85892912510359) true).map Grid.toRows)
private def box12271_2_gram39_right : Option (Grid 12) := box12271_2_gram39_rightRows.map Grid.ofRows
private theorem box12271_2_gram39_right_eq : splitChild? row12271Orientation.signs box12271_2_gram39_run0 0 0 3 11 (-85892912510359) true = box12271_2_gram39_right := by decide +kernel

private def box12271_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram39_left.bind (run row12271Orientation.signs 32 0x615363b2635261525132213065a732b6a6b3b25332606320321060522130321065a7a6b32130632032102130321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3))).map Grid.toRows)
private def box12271_2_gram40_run0 : Option (Grid 12) := box12271_2_gram40_run0Rows.map Grid.ofRows
private theorem box12271_2_gram40_run0_eq : (box12271_2_gram39_left.bind (run row12271Orientation.signs 32 0x615363b2635261525132213065a732b6a6b3b25332606320321060522130321065a7a6b32130632032102130321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3)) = box12271_2_gram40_run0 := by decide +kernel

private def box12271_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram40_run0.bind (run row12271Orientation.signs 5 0x615363b2635261525132))).map Grid.toRows)
private def box12271_2_gram40_run32 : Option (Grid 12) := box12271_2_gram40_run32Rows.map Grid.ofRows
private theorem box12271_2_gram40_run32_eq : (box12271_2_gram40_run0.bind (run row12271Orientation.signs 5 0x615363b2635261525132)) = box12271_2_gram40_run32 := by decide +kernel

private theorem box12271_2_gram40_run : box12271_2_gram39_left.bind (run row12271Orientation.signs 37 0x615363b2635261525132213065a732b6a6b3b25332606320321060522130321065a7a6b32130632032102130321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3) = box12271_2_gram40_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0x615363b2635261525132213065a732b6a6b3b25332606320321060522130321065a7a6b32130632032102130321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3 box12271_2_gram40_run0_eq (box12271_2_gram40_run32_eq)

def box12271_2_gram40 : Tree 12 := .close 37 0x615363b2635261525132213065a732b6a6b3b25332606320321060522130321065a7a6b32130632032102130321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3
private theorem box12271_2_gram40_checked : box12271_2_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram40_run (by decide +kernel)

private def box12271_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram39_right.bind (run row12271Orientation.signs 30 0x321021bab1a7b19732b6a286a2b58265a194a983978386736573a173b2639163b253613093b863b853a8a8b793b763b7a37587b3a6b3a5b375b3b173))).map Grid.toRows)
private def box12271_2_gram41_run0 : Option (Grid 12) := box12271_2_gram41_run0Rows.map Grid.ofRows
private theorem box12271_2_gram41_run0_eq : (box12271_2_gram39_right.bind (run row12271Orientation.signs 30 0x321021bab1a7b19732b6a286a2b58265a194a983978386736573a173b2639163b253613093b863b853a8a8b793b763b7a37587b3a6b3a5b375b3b173)) = box12271_2_gram41_run0 := by decide +kernel

private theorem box12271_2_gram41_run : box12271_2_gram39_right.bind (run row12271Orientation.signs 30 0x321021bab1a7b19732b6a286a2b58265a194a983978386736573a173b2639163b253613093b863b853a8a8b793b763b7a37587b3a6b3a5b375b3b173) = box12271_2_gram41_run0 :=
  box12271_2_gram41_run0_eq

def box12271_2_gram41 : Tree 12 := .close 30 0x321021bab1a7b19732b6a286a2b58265a194a983978386736573a173b2639163b253613093b863b853a8a8b793b763b7a37587b3a6b3a5b375b3b173
private theorem box12271_2_gram41_checked : box12271_2_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram41_run (by decide +kernel)

def box12271_2_gram39 : Tree 12 := .split 3 0x6052512050b8 3 11 (-85892912510359) box12271_2_gram40 box12271_2_gram41
private theorem box12271_2_gram39_checked : box12271_2_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram39_run box12271_2_gram39_left_eq box12271_2_gram39_right_eq box12271_2_gram40_checked box12271_2_gram41_checked

def box12271_2_gram35 : Tree 12 := .split 5 0x657393b863b893b763b7 0 11 (59220028367659) box12271_2_gram36 box12271_2_gram39
private theorem box12271_2_gram35_checked : box12271_2_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram35_run box12271_2_gram35_left_eq box12271_2_gram35_right_eq box12271_2_gram36_checked box12271_2_gram39_checked

def box12271_2_gram17 : Tree 12 := .split 0 0x0 3 11 (-125560671960010) box12271_2_gram18 box12271_2_gram35
private theorem box12271_2_gram17_checked : box12271_2_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_2_gram17_run box12271_2_gram17_left_eq box12271_2_gram17_right_eq box12271_2_gram18_checked box12271_2_gram35_checked

private def box12271_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram16_right.bind (run row12271Orientation.signs 4 0x93b7b31090b8b120))).map Grid.toRows)
private def box12271_2_gram42_run0 : Option (Grid 12) := box12271_2_gram42_run0Rows.map Grid.ofRows
private theorem box12271_2_gram42_run0_eq : (box12271_2_gram16_right.bind (run row12271Orientation.signs 4 0x93b7b31090b8b120)) = box12271_2_gram42_run0 := by decide +kernel

private theorem box12271_2_gram42_run : box12271_2_gram16_right.bind (run row12271Orientation.signs 4 0x93b7b31090b8b120) = box12271_2_gram42_run0 :=
  box12271_2_gram42_run0_eq

private def box12271_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram42_run0 0 0 3 11 (-95816279728862) false).map Grid.toRows)
private def box12271_2_gram42_left : Option (Grid 12) := box12271_2_gram42_leftRows.map Grid.ofRows
private theorem box12271_2_gram42_left_eq : splitChild? row12271Orientation.signs box12271_2_gram42_run0 0 0 3 11 (-95816279728862) false = box12271_2_gram42_left := by decide +kernel

private def box12271_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_2_gram42_run0 0 0 3 11 (-95816279728862) true).map Grid.toRows)
private def box12271_2_gram42_right : Option (Grid 12) := box12271_2_gram42_rightRows.map Grid.ofRows
private theorem box12271_2_gram42_right_eq : splitChild? row12271Orientation.signs box12271_2_gram42_run0 0 0 3 11 (-95816279728862) true = box12271_2_gram42_right := by decide +kernel

private def box12271_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram42_left.bind (run row12271Orientation.signs 22 0x321021b992b832b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130))).map Grid.toRows)
private def box12271_2_gram43_run0 : Option (Grid 12) := box12271_2_gram43_run0Rows.map Grid.ofRows
private theorem box12271_2_gram43_run0_eq : (box12271_2_gram42_left.bind (run row12271Orientation.signs 22 0x321021b992b832b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130)) = box12271_2_gram43_run0 := by decide +kernel

private theorem box12271_2_gram43_run : box12271_2_gram42_left.bind (run row12271Orientation.signs 22 0x321021b992b832b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130) = box12271_2_gram43_run0 :=
  box12271_2_gram43_run0_eq

def box12271_2_gram43 : Tree 12 := .close 22 0x321021b992b832b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130
private theorem box12271_2_gram43_checked : box12271_2_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box12271_2_gram43_run (by decide +kernel)

private def box12271_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_2_gram42_right.bind (run row12271Orientation.signs 15 0x971091a4a9839783a18391839031817070b997b893b893b7a37587b3a5b3))).map Grid.toRows)
private def box12271_2_gram44_run0 : Option (Grid 12) := box12271_2_gram44_run0Rows.map Grid.ofRows
private theorem box12271_2_gram44_run0_eq : (box12271_2_gram42_right.bind (run row12271Orientation.signs 15 0x971091a4a9839783a18391839031817070b997b893b893b7a37587b3a5b3)) = box12271_2_gram44_run0 := by decide +kernel

private theorem box12271_2_gram44_run : box12271_2_gram42_right.bind (run row12271Orientation.signs 15 0x971091a4a9839783a18391839031817070b997b893b893b7a37587b3a5b3) = box12271_2_gram44_run0 :=
  box12271_2_gram44_run0_eq

def box12271_2_gram44 : Tree 12 := .close 15 0x971091a4a9839783a18391839031817070b997b893b893b7a37587b3a5b3
private theorem box12271_2_gram44_checked : box12271_2_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box12271_2_gram44_run (by decide +kernel)

def box12271_2_gram42 : Tree 12 := .split 4 0x93b7b31090b8b120 3 11 (-95816279728862) box12271_2_gram43 box12271_2_gram44
private theorem box12271_2_gram42_checked : box12271_2_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram42_run box12271_2_gram42_left_eq box12271_2_gram42_right_eq box12271_2_gram43_checked box12271_2_gram44_checked

def box12271_2_gram16 : Tree 12 := .split 1 0x90b8 0 11 (107778749198210) box12271_2_gram17 box12271_2_gram42
private theorem box12271_2_gram16_checked : box12271_2_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_2_gram16_run box12271_2_gram16_left_eq box12271_2_gram16_right_eq box12271_2_gram17_checked box12271_2_gram42_checked

def box12271_2_gram0 : Tree 12 := .split 15 0xb285321082b5b285213082b5b285321082b5b2852130321082b5b285b3a8 0 11 (10661307537108) box12271_2_gram1 box12271_2_gram16
private theorem box12271_2_gram0_checked : box12271_2_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_2_start = true :=
  Tree.checkToFrom_split_eq box12271_2_gram0_run box12271_2_gram0_left_eq box12271_2_gram0_right_eq box12271_2_gram1_checked box12271_2_gram16_checked

def box12271_2 : CoherenceTree 12 := .box box12271_2_gram0

theorem box12271_2_checked : box12271_2.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12271_2_gram0)
    box12271_2_start_eq box12271_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
