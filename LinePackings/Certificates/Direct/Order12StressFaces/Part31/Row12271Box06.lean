module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12271_6_start : Option (Grid 12) := box12271_6_startRows.map Grid.ofRows
private theorem box12271_6_start_eq : (some (angleStart row12271Pattern row12271Cuts (206004498580110, 206373934487043))) = box12271_6_start := by decide +kernel

private def box12271_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_start.bind (run row12271Orientation.signs 13 0xb2852130321082b5b2852130321082b5b28521303210b3a8a083))).map Grid.toRows)
private def box12271_6_gram0_run0 : Option (Grid 12) := box12271_6_gram0_run0Rows.map Grid.ofRows
private theorem box12271_6_gram0_run0_eq : (box12271_6_start.bind (run row12271Orientation.signs 13 0xb2852130321082b5b2852130321082b5b28521303210b3a8a083)) = box12271_6_gram0_run0 := by decide +kernel

private theorem box12271_6_gram0_run : box12271_6_start.bind (run row12271Orientation.signs 13 0xb2852130321082b5b2852130321082b5b28521303210b3a8a083) = box12271_6_gram0_run0 :=
  box12271_6_gram0_run0_eq

private def box12271_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_run0 0 0 0 11 (13887338754384) false).map Grid.toRows)
private def box12271_6_gram0_left : Option (Grid 12) := box12271_6_gram0_leftRows.map Grid.ofRows
private theorem box12271_6_gram0_left_eq : splitChild? row12271Orientation.signs box12271_6_gram0_run0 0 0 0 11 (13887338754384) false = box12271_6_gram0_left := by decide +kernel

private def box12271_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_run0 0 0 0 11 (13887338754384) true).map Grid.toRows)
private def box12271_6_gram0_right : Option (Grid 12) := box12271_6_gram0_rightRows.map Grid.ofRows
private theorem box12271_6_gram0_right_eq : splitChild? row12271Orientation.signs box12271_6_gram0_run0 0 0 0 11 (13887338754384) true = box12271_6_gram0_right := by decide +kernel

private theorem box12271_6_gram1_run : box12271_6_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram0_left

private def box12271_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_left 0 0 0 11 (-82355959111945) false).map Grid.toRows)
private def box12271_6_gram1_left : Option (Grid 12) := box12271_6_gram1_leftRows.map Grid.ofRows
private theorem box12271_6_gram1_left_eq : splitChild? row12271Orientation.signs box12271_6_gram0_left 0 0 0 11 (-82355959111945) false = box12271_6_gram1_left := by decide +kernel

private def box12271_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_left 0 0 0 11 (-82355959111945) true).map Grid.toRows)
private def box12271_6_gram1_right : Option (Grid 12) := box12271_6_gram1_rightRows.map Grid.ofRows
private theorem box12271_6_gram1_right_eq : splitChild? row12271Orientation.signs box12271_6_gram0_left 0 0 0 11 (-82355959111945) true = box12271_6_gram1_right := by decide +kernel

private def box12271_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram1_left.bind (run row12271Orientation.signs 1 0xb180))).map Grid.toRows)
private def box12271_6_gram2_run0 : Option (Grid 12) := box12271_6_gram2_run0Rows.map Grid.ofRows
private theorem box12271_6_gram2_run0_eq : (box12271_6_gram1_left.bind (run row12271Orientation.signs 1 0xb180)) = box12271_6_gram2_run0 := by decide +kernel

private theorem box12271_6_gram2_run : box12271_6_gram1_left.bind (run row12271Orientation.signs 1 0xb180) = box12271_6_gram2_run0 :=
  box12271_6_gram2_run0_eq

private def box12271_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram2_run0 0 0 3 11 (-141717614266053) false).map Grid.toRows)
private def box12271_6_gram2_left : Option (Grid 12) := box12271_6_gram2_leftRows.map Grid.ofRows
private theorem box12271_6_gram2_left_eq : splitChild? row12271Orientation.signs box12271_6_gram2_run0 0 0 3 11 (-141717614266053) false = box12271_6_gram2_left := by decide +kernel

private def box12271_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram2_run0 0 0 3 11 (-141717614266053) true).map Grid.toRows)
private def box12271_6_gram2_right : Option (Grid 12) := box12271_6_gram2_rightRows.map Grid.ofRows
private theorem box12271_6_gram2_right_eq : splitChild? row12271Orientation.signs box12271_6_gram2_run0 0 0 3 11 (-141717614266053) true = box12271_6_gram2_right := by decide +kernel

private def box12271_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073))).map Grid.toRows)
private def box12271_6_gram3_run0 : Option (Grid 12) := box12271_6_gram3_run0Rows.map Grid.ofRows
private theorem box12271_6_gram3_run0_eq : (box12271_6_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073)) = box12271_6_gram3_run0 := by decide +kernel

private theorem box12271_6_gram3_run : box12271_6_gram2_left.bind (run row12271Orientation.signs 5 0x5173875353b8b183b073) = box12271_6_gram3_run0 :=
  box12271_6_gram3_run0_eq

private def box12271_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram3_run0 0 0 0 11 (-125448005572728) false).map Grid.toRows)
private def box12271_6_gram3_left : Option (Grid 12) := box12271_6_gram3_leftRows.map Grid.ofRows
private theorem box12271_6_gram3_left_eq : splitChild? row12271Orientation.signs box12271_6_gram3_run0 0 0 0 11 (-125448005572728) false = box12271_6_gram3_left := by decide +kernel

private def box12271_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram3_run0 0 0 0 11 (-125448005572728) true).map Grid.toRows)
private def box12271_6_gram3_right : Option (Grid 12) := box12271_6_gram3_rightRows.map Grid.ofRows
private theorem box12271_6_gram3_right_eq : splitChild? row12271Orientation.signs box12271_6_gram3_run0 0 0 0 11 (-125448005572728) true = box12271_6_gram3_right := by decide +kernel

private def box12271_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130))).map Grid.toRows)
private def box12271_6_gram4_run0 : Option (Grid 12) := box12271_6_gram4_run0Rows.map Grid.ofRows
private theorem box12271_6_gram4_run0_eq : (box12271_6_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130)) = box12271_6_gram4_run0 := by decide +kernel

private theorem box12271_6_gram4_run : box12271_6_gram3_left.bind (run row12271Orientation.signs 5 0xb073705350b2b210b130) = box12271_6_gram4_run0 :=
  box12271_6_gram4_run0_eq

def box12271_6_gram4 : Tree 12 := .close 5 0xb073705350b2b210b130
private theorem box12271_6_gram4_checked : box12271_6_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram4_run (by decide +kernel)

private def box12271_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130))).map Grid.toRows)
private def box12271_6_gram5_run0 : Option (Grid 12) := box12271_6_gram5_run0Rows.map Grid.ofRows
private theorem box12271_6_gram5_run0_eq : (box12271_6_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130)) = box12271_6_gram5_run0 := by decide +kernel

private theorem box12271_6_gram5_run : box12271_6_gram3_right.bind (run row12271Orientation.signs 4 0x50b2b21050b8b130) = box12271_6_gram5_run0 :=
  box12271_6_gram5_run0_eq

private def box12271_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram5_run0 0 0 3 11 (-174045774376548) false).map Grid.toRows)
private def box12271_6_gram5_left : Option (Grid 12) := box12271_6_gram5_leftRows.map Grid.ofRows
private theorem box12271_6_gram5_left_eq : splitChild? row12271Orientation.signs box12271_6_gram5_run0 0 0 3 11 (-174045774376548) false = box12271_6_gram5_left := by decide +kernel

private def box12271_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram5_run0 0 0 3 11 (-174045774376548) true).map Grid.toRows)
private def box12271_6_gram5_right : Option (Grid 12) := box12271_6_gram5_rightRows.map Grid.ofRows
private theorem box12271_6_gram5_right_eq : splitChild? row12271Orientation.signs box12271_6_gram5_run0 0 0 3 11 (-174045774376548) true = box12271_6_gram5_right := by decide +kernel

private def box12271_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3))).map Grid.toRows)
private def box12271_6_gram6_run0 : Option (Grid 12) := box12271_6_gram6_run0Rows.map Grid.ofRows
private theorem box12271_6_gram6_run0_eq : (box12271_6_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3)) = box12271_6_gram6_run0 := by decide +kernel

private theorem box12271_6_gram6_run : box12271_6_gram5_left.bind (run row12271Orientation.signs 4 0xb07370b8708587b3) = box12271_6_gram6_run0 :=
  box12271_6_gram6_run0_eq

def box12271_6_gram6 : Tree 12 := .close 4 0xb07370b8708587b3
private theorem box12271_6_gram6_checked : box12271_6_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram6_run (by decide +kernel)

private def box12271_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram5_right.bind (run row12271Orientation.signs 8 0x705350b270515130b21053b851b0b130))).map Grid.toRows)
private def box12271_6_gram7_run0 : Option (Grid 12) := box12271_6_gram7_run0Rows.map Grid.ofRows
private theorem box12271_6_gram7_run0_eq : (box12271_6_gram5_right.bind (run row12271Orientation.signs 8 0x705350b270515130b21053b851b0b130)) = box12271_6_gram7_run0 := by decide +kernel

private theorem box12271_6_gram7_run : box12271_6_gram5_right.bind (run row12271Orientation.signs 8 0x705350b270515130b21053b851b0b130) = box12271_6_gram7_run0 :=
  box12271_6_gram7_run0_eq

def box12271_6_gram7 : Tree 12 := .close 8 0x705350b270515130b21053b851b0b130
private theorem box12271_6_gram7_checked : box12271_6_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram7_run (by decide +kernel)

def box12271_6_gram5 : Tree 12 := .split 4 0x50b2b21050b8b130 3 11 (-174045774376548) box12271_6_gram6 box12271_6_gram7
private theorem box12271_6_gram5_checked : box12271_6_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram5_run box12271_6_gram5_left_eq box12271_6_gram5_right_eq box12271_6_gram6_checked box12271_6_gram7_checked

def box12271_6_gram3 : Tree 12 := .split 5 0x5173875353b8b183b073 0 11 (-125448005572728) box12271_6_gram4 box12271_6_gram5
private theorem box12271_6_gram3_checked : box12271_6_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram3_run box12271_6_gram3_left_eq box12271_6_gram3_right_eq box12271_6_gram4_checked box12271_6_gram5_checked

private def box12271_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram2_right.bind (run row12271Orientation.signs 27 0x705350b270515130512053b850a8a0b5a5b3b25350b2a04151b0b1302130b320b210321053b8a3b7a1b721b0b380b13050b8b083b173))).map Grid.toRows)
private def box12271_6_gram8_run0 : Option (Grid 12) := box12271_6_gram8_run0Rows.map Grid.ofRows
private theorem box12271_6_gram8_run0_eq : (box12271_6_gram2_right.bind (run row12271Orientation.signs 27 0x705350b270515130512053b850a8a0b5a5b3b25350b2a04151b0b1302130b320b210321053b8a3b7a1b721b0b380b13050b8b083b173)) = box12271_6_gram8_run0 := by decide +kernel

private theorem box12271_6_gram8_run : box12271_6_gram2_right.bind (run row12271Orientation.signs 27 0x705350b270515130512053b850a8a0b5a5b3b25350b2a04151b0b1302130b320b210321053b8a3b7a1b721b0b380b13050b8b083b173) = box12271_6_gram8_run0 :=
  box12271_6_gram8_run0_eq

def box12271_6_gram8 : Tree 12 := .close 27 0x705350b270515130512053b850a8a0b5a5b3b25350b2a04151b0b1302130b320b210321053b8a3b7a1b721b0b380b13050b8b083b173
private theorem box12271_6_gram8_checked : box12271_6_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram8_run (by decide +kernel)

def box12271_6_gram2 : Tree 12 := .split 1 0xb180 3 11 (-141717614266053) box12271_6_gram3 box12271_6_gram8
private theorem box12271_6_gram2_checked : box12271_6_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram2_run box12271_6_gram2_left_eq box12271_6_gram2_right_eq box12271_6_gram3_checked box12271_6_gram8_checked

private theorem box12271_6_gram9_run : box12271_6_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram1_right

private def box12271_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram1_right 0 0 3 11 (-128094201590957) false).map Grid.toRows)
private def box12271_6_gram9_left : Option (Grid 12) := box12271_6_gram9_leftRows.map Grid.ofRows
private theorem box12271_6_gram9_left_eq : splitChild? row12271Orientation.signs box12271_6_gram1_right 0 0 3 11 (-128094201590957) false = box12271_6_gram9_left := by decide +kernel

private def box12271_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram1_right 0 0 3 11 (-128094201590957) true).map Grid.toRows)
private def box12271_6_gram9_right : Option (Grid 12) := box12271_6_gram9_rightRows.map Grid.ofRows
private theorem box12271_6_gram9_right_eq : splitChild? row12271Orientation.signs box12271_6_gram1_right 0 0 3 11 (-128094201590957) true = box12271_6_gram9_right := by decide +kernel

private def box12271_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8))).map Grid.toRows)
private def box12271_6_gram10_run0 : Option (Grid 12) := box12271_6_gram10_run0Rows.map Grid.ofRows
private theorem box12271_6_gram10_run0_eq : (box12271_6_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8)) = box12271_6_gram10_run0 := by decide +kernel

private theorem box12271_6_gram10_run : box12271_6_gram9_left.bind (run row12271Orientation.signs 2 0x875353b8) = box12271_6_gram10_run0 :=
  box12271_6_gram10_run0_eq

private def box12271_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram10_run0 0 0 0 11 (-34234310178781) false).map Grid.toRows)
private def box12271_6_gram10_left : Option (Grid 12) := box12271_6_gram10_leftRows.map Grid.ofRows
private theorem box12271_6_gram10_left_eq : splitChild? row12271Orientation.signs box12271_6_gram10_run0 0 0 0 11 (-34234310178781) false = box12271_6_gram10_left := by decide +kernel

private def box12271_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram10_run0 0 0 0 11 (-34234310178781) true).map Grid.toRows)
private def box12271_6_gram10_right : Option (Grid 12) := box12271_6_gram10_rightRows.map Grid.ofRows
private theorem box12271_6_gram10_right_eq : splitChild? row12271Orientation.signs box12271_6_gram10_run0 0 0 0 11 (-34234310178781) true = box12271_6_gram10_right := by decide +kernel

private def box12271_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram10_left.bind (run row12271Orientation.signs 4 0x50b2b25050b850b2))).map Grid.toRows)
private def box12271_6_gram11_run0 : Option (Grid 12) := box12271_6_gram11_run0Rows.map Grid.ofRows
private theorem box12271_6_gram11_run0_eq : (box12271_6_gram10_left.bind (run row12271Orientation.signs 4 0x50b2b25050b850b2)) = box12271_6_gram11_run0 := by decide +kernel

private theorem box12271_6_gram11_run : box12271_6_gram10_left.bind (run row12271Orientation.signs 4 0x50b2b25050b850b2) = box12271_6_gram11_run0 :=
  box12271_6_gram11_run0_eq

private def box12271_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram11_run0 0 0 3 11 (-167234068039000) false).map Grid.toRows)
private def box12271_6_gram11_left : Option (Grid 12) := box12271_6_gram11_leftRows.map Grid.ofRows
private theorem box12271_6_gram11_left_eq : splitChild? row12271Orientation.signs box12271_6_gram11_run0 0 0 3 11 (-167234068039000) false = box12271_6_gram11_left := by decide +kernel

private def box12271_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram11_run0 0 0 3 11 (-167234068039000) true).map Grid.toRows)
private def box12271_6_gram11_right : Option (Grid 12) := box12271_6_gram11_rightRows.map Grid.ofRows
private theorem box12271_6_gram11_right_eq : splitChild? row12271Orientation.signs box12271_6_gram11_run0 0 0 3 11 (-167234068039000) true = box12271_6_gram11_right := by decide +kernel

private def box12271_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram11_left.bind (run row12271Orientation.signs 28 0x321021b932b892b682b5b28591b282b092b682b5b28582b021b0b250b13082b5507350b2b052b25070b8b1838173b073507353b870b887b3))).map Grid.toRows)
private def box12271_6_gram12_run0 : Option (Grid 12) := box12271_6_gram12_run0Rows.map Grid.ofRows
private theorem box12271_6_gram12_run0_eq : (box12271_6_gram11_left.bind (run row12271Orientation.signs 28 0x321021b932b892b682b5b28591b282b092b682b5b28582b021b0b250b13082b5507350b2b052b25070b8b1838173b073507353b870b887b3)) = box12271_6_gram12_run0 := by decide +kernel

private theorem box12271_6_gram12_run : box12271_6_gram11_left.bind (run row12271Orientation.signs 28 0x321021b932b892b682b5b28591b282b092b682b5b28582b021b0b250b13082b5507350b2b052b25070b8b1838173b073507353b870b887b3) = box12271_6_gram12_run0 :=
  box12271_6_gram12_run0_eq

def box12271_6_gram12 : Tree 12 := .close 28 0x321021b932b892b682b5b28591b282b092b682b5b28582b021b0b250b13082b5507350b2b052b25070b8b1838173b073507353b870b887b3
private theorem box12271_6_gram12_checked : box12271_6_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram12_run (by decide +kernel)

private def box12271_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram11_right.bind (run row12271Orientation.signs 25 0xa063a053605360b250b2b0526532a5b032b06370b2506520a0b7a087b073a073607350738753705353b870b8a3b763b787b3))).map Grid.toRows)
private def box12271_6_gram13_run0 : Option (Grid 12) := box12271_6_gram13_run0Rows.map Grid.ofRows
private theorem box12271_6_gram13_run0_eq : (box12271_6_gram11_right.bind (run row12271Orientation.signs 25 0xa063a053605360b250b2b0526532a5b032b06370b2506520a0b7a087b073a073607350738753705353b870b8a3b763b787b3)) = box12271_6_gram13_run0 := by decide +kernel

private theorem box12271_6_gram13_run : box12271_6_gram11_right.bind (run row12271Orientation.signs 25 0xa063a053605360b250b2b0526532a5b032b06370b2506520a0b7a087b073a073607350738753705353b870b8a3b763b787b3) = box12271_6_gram13_run0 :=
  box12271_6_gram13_run0_eq

def box12271_6_gram13 : Tree 12 := .close 25 0xa063a053605360b250b2b0526532a5b032b06370b2506520a0b7a087b073a073607350738753705353b870b8a3b763b787b3
private theorem box12271_6_gram13_checked : box12271_6_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram13_run (by decide +kernel)

def box12271_6_gram11 : Tree 12 := .split 4 0x50b2b25050b850b2 3 11 (-167234068039000) box12271_6_gram12 box12271_6_gram13
private theorem box12271_6_gram11_checked : box12271_6_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram11_run box12271_6_gram11_left_eq box12271_6_gram11_right_eq box12271_6_gram12_checked box12271_6_gram13_checked

private def box12271_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8))).map Grid.toRows)
private def box12271_6_gram14_run0 : Option (Grid 12) := box12271_6_gram14_run0Rows.map Grid.ofRows
private theorem box12271_6_gram14_run0_eq : (box12271_6_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8)) = box12271_6_gram14_run0 := by decide +kernel

private theorem box12271_6_gram14_run : box12271_6_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8) = box12271_6_gram14_run0 :=
  box12271_6_gram14_run0_eq

private def box12271_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram14_run0 0 0 3 11 (-167234068039000) false).map Grid.toRows)
private def box12271_6_gram14_left : Option (Grid 12) := box12271_6_gram14_leftRows.map Grid.ofRows
private theorem box12271_6_gram14_left_eq : splitChild? row12271Orientation.signs box12271_6_gram14_run0 0 0 3 11 (-167234068039000) false = box12271_6_gram14_left := by decide +kernel

private def box12271_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram14_run0 0 0 3 11 (-167234068039000) true).map Grid.toRows)
private def box12271_6_gram14_right : Option (Grid 12) := box12271_6_gram14_rightRows.map Grid.ofRows
private theorem box12271_6_gram14_right_eq : splitChild? row12271Orientation.signs box12271_6_gram14_run0 0 0 3 11 (-167234068039000) true = box12271_6_gram14_right := by decide +kernel

private theorem box12271_6_gram15_run : box12271_6_gram14_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram14_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram14_left

private def box12271_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram14_left 0 0 0 11 (-10173485712199) false).map Grid.toRows)
private def box12271_6_gram15_left : Option (Grid 12) := box12271_6_gram15_leftRows.map Grid.ofRows
private theorem box12271_6_gram15_left_eq : splitChild? row12271Orientation.signs box12271_6_gram14_left 0 0 0 11 (-10173485712199) false = box12271_6_gram15_left := by decide +kernel

private def box12271_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram14_left 0 0 0 11 (-10173485712199) true).map Grid.toRows)
private def box12271_6_gram15_right : Option (Grid 12) := box12271_6_gram15_rightRows.map Grid.ofRows
private theorem box12271_6_gram15_right_eq : splitChild? row12271Orientation.signs box12271_6_gram14_left 0 0 0 11 (-10173485712199) true = box12271_6_gram15_right := by decide +kernel

private def box12271_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram15_left.bind (run row12271Orientation.signs 21 0x321021b932b892b682b5b285b18391b281b282b0b2802130321032b892b682b5b285b18382b0b250b130))).map Grid.toRows)
private def box12271_6_gram16_run0 : Option (Grid 12) := box12271_6_gram16_run0Rows.map Grid.ofRows
private theorem box12271_6_gram16_run0_eq : (box12271_6_gram15_left.bind (run row12271Orientation.signs 21 0x321021b932b892b682b5b285b18391b281b282b0b2802130321032b892b682b5b285b18382b0b250b130)) = box12271_6_gram16_run0 := by decide +kernel

private theorem box12271_6_gram16_run : box12271_6_gram15_left.bind (run row12271Orientation.signs 21 0x321021b932b892b682b5b285b18391b281b282b0b2802130321032b892b682b5b285b18382b0b250b130) = box12271_6_gram16_run0 :=
  box12271_6_gram16_run0_eq

def box12271_6_gram16 : Tree 12 := .close 21 0x321021b932b892b682b5b285b18391b281b282b0b2802130321032b892b682b5b285b18382b0b250b130
private theorem box12271_6_gram16_checked : box12271_6_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram16_run (by decide +kernel)

private def box12271_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram15_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b5b28592b182b021b0b120b28582b0b250b130))).map Grid.toRows)
private def box12271_6_gram17_run0 : Option (Grid 12) := box12271_6_gram17_run0Rows.map Grid.ofRows
private theorem box12271_6_gram17_run0_eq : (box12271_6_gram15_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b5b28592b182b021b0b120b28582b0b250b130)) = box12271_6_gram17_run0 := by decide +kernel

private theorem box12271_6_gram17_run : box12271_6_gram15_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b5b28592b182b021b0b120b28582b0b250b130) = box12271_6_gram17_run0 :=
  box12271_6_gram17_run0_eq

def box12271_6_gram17 : Tree 12 := .close 14 0x321021b932b892b682b5b28592b182b021b0b120b28582b0b250b130
private theorem box12271_6_gram17_checked : box12271_6_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram17_run (by decide +kernel)

def box12271_6_gram15 : Tree 12 := .split 0 0x0 0 11 (-10173485712199) box12271_6_gram16 box12271_6_gram17
private theorem box12271_6_gram15_checked : box12271_6_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram15_run box12271_6_gram15_left_eq box12271_6_gram15_right_eq box12271_6_gram16_checked box12271_6_gram17_checked

private def box12271_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram14_right.bind (run row12271Orientation.signs 32 0x61b7b1a7a194a983a15393b291b261b2b132513232b0213061205120321032b892b682b5b28560b282b0213032b882b5b28582b0b250507370b893b7a5b3b183875353b8a3b7))).map Grid.toRows)
private def box12271_6_gram18_run0 : Option (Grid 12) := box12271_6_gram18_run0Rows.map Grid.ofRows
private theorem box12271_6_gram18_run0_eq : (box12271_6_gram14_right.bind (run row12271Orientation.signs 32 0x61b7b1a7a194a983a15393b291b261b2b132513232b0213061205120321032b892b682b5b28560b282b0213032b882b5b28582b0b250507370b893b7a5b3b183875353b8a3b7)) = box12271_6_gram18_run0 := by decide +kernel

private def box12271_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram18_run0.bind (run row12271Orientation.signs 3 0x61b7b1a7a194))).map Grid.toRows)
private def box12271_6_gram18_run32 : Option (Grid 12) := box12271_6_gram18_run32Rows.map Grid.ofRows
private theorem box12271_6_gram18_run32_eq : (box12271_6_gram18_run0.bind (run row12271Orientation.signs 3 0x61b7b1a7a194)) = box12271_6_gram18_run32 := by decide +kernel

private theorem box12271_6_gram18_run : box12271_6_gram14_right.bind (run row12271Orientation.signs 35 0x61b7b1a7a194a983a15393b291b261b2b132513232b0213061205120321032b892b682b5b28560b282b0213032b882b5b28582b0b250507370b893b7a5b3b183875353b8a3b7) = box12271_6_gram18_run32 :=
  run_from_eq row12271Orientation.signs 32 3 0x61b7b1a7a194a983a15393b291b261b2b132513232b0213061205120321032b892b682b5b28560b282b0213032b882b5b28582b0b250507370b893b7a5b3b183875353b8a3b7 box12271_6_gram18_run0_eq (box12271_6_gram18_run32_eq)

def box12271_6_gram18 : Tree 12 := .close 35 0x61b7b1a7a194a983a15393b291b261b2b132513232b0213061205120321032b892b682b5b28560b282b0213032b882b5b28582b0b250507370b893b7a5b3b183875353b8a3b7
private theorem box12271_6_gram18_checked : box12271_6_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram18_run (by decide +kernel)

def box12271_6_gram14 : Tree 12 := .split 4 0x82b5b25050b250b8 3 11 (-167234068039000) box12271_6_gram15 box12271_6_gram18
private theorem box12271_6_gram14_checked : box12271_6_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram14_run box12271_6_gram14_left_eq box12271_6_gram14_right_eq box12271_6_gram15_checked box12271_6_gram18_checked

def box12271_6_gram10 : Tree 12 := .split 2 0x875353b8 0 11 (-34234310178781) box12271_6_gram11 box12271_6_gram14
private theorem box12271_6_gram10_checked : box12271_6_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram10_run box12271_6_gram10_left_eq box12271_6_gram10_right_eq box12271_6_gram11_checked box12271_6_gram14_checked

private def box12271_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram9_right.bind (run row12271Orientation.signs 19 0x206565b360b363b0b360652050b8b0635062b052605260b365736073507363b870b863b787b3))).map Grid.toRows)
private def box12271_6_gram19_run0 : Option (Grid 12) := box12271_6_gram19_run0Rows.map Grid.ofRows
private theorem box12271_6_gram19_run0_eq : (box12271_6_gram9_right.bind (run row12271Orientation.signs 19 0x206565b360b363b0b360652050b8b0635062b052605260b365736073507363b870b863b787b3)) = box12271_6_gram19_run0 := by decide +kernel

private theorem box12271_6_gram19_run : box12271_6_gram9_right.bind (run row12271Orientation.signs 19 0x206565b360b363b0b360652050b8b0635062b052605260b365736073507363b870b863b787b3) = box12271_6_gram19_run0 :=
  box12271_6_gram19_run0_eq

def box12271_6_gram19 : Tree 12 := .close 19 0x206565b360b363b0b360652050b8b0635062b052605260b365736073507363b870b863b787b3
private theorem box12271_6_gram19_checked : box12271_6_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram19_run (by decide +kernel)

def box12271_6_gram9 : Tree 12 := .split 0 0x0 3 11 (-128094201590957) box12271_6_gram10 box12271_6_gram19
private theorem box12271_6_gram9_checked : box12271_6_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram9_run box12271_6_gram9_left_eq box12271_6_gram9_right_eq box12271_6_gram10_checked box12271_6_gram19_checked

def box12271_6_gram1 : Tree 12 := .split 0 0x0 0 11 (-82355959111945) box12271_6_gram2 box12271_6_gram9
private theorem box12271_6_gram1_checked : box12271_6_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram1_run box12271_6_gram1_left_eq box12271_6_gram1_right_eq box12271_6_gram2_checked box12271_6_gram9_checked

private theorem box12271_6_gram20_run : box12271_6_gram0_right.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram0_right :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram0_right

private def box12271_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_right 0 0 0 11 (110130636620713) false).map Grid.toRows)
private def box12271_6_gram20_left : Option (Grid 12) := box12271_6_gram20_leftRows.map Grid.ofRows
private theorem box12271_6_gram20_left_eq : splitChild? row12271Orientation.signs box12271_6_gram0_right 0 0 0 11 (110130636620713) false = box12271_6_gram20_left := by decide +kernel

private def box12271_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram0_right 0 0 0 11 (110130636620713) true).map Grid.toRows)
private def box12271_6_gram20_right : Option (Grid 12) := box12271_6_gram20_rightRows.map Grid.ofRows
private theorem box12271_6_gram20_right_eq : splitChild? row12271Orientation.signs box12271_6_gram0_right 0 0 0 11 (110130636620713) true = box12271_6_gram20_right := by decide +kernel

private theorem box12271_6_gram21_run : box12271_6_gram20_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram20_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram20_left

private def box12271_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram20_left 0 0 3 11 (-128094201590957) false).map Grid.toRows)
private def box12271_6_gram21_left : Option (Grid 12) := box12271_6_gram21_leftRows.map Grid.ofRows
private theorem box12271_6_gram21_left_eq : splitChild? row12271Orientation.signs box12271_6_gram20_left 0 0 3 11 (-128094201590957) false = box12271_6_gram21_left := by decide +kernel

private def box12271_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram20_left 0 0 3 11 (-128094201590957) true).map Grid.toRows)
private def box12271_6_gram21_right : Option (Grid 12) := box12271_6_gram21_rightRows.map Grid.ofRows
private theorem box12271_6_gram21_right_eq : splitChild? row12271Orientation.signs box12271_6_gram20_left 0 0 3 11 (-128094201590957) true = box12271_6_gram21_right := by decide +kernel

private theorem box12271_6_gram22_run : box12271_6_gram21_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram21_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram21_left

private def box12271_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram21_left 0 0 0 11 (62008987687548) false).map Grid.toRows)
private def box12271_6_gram22_left : Option (Grid 12) := box12271_6_gram22_leftRows.map Grid.ofRows
private theorem box12271_6_gram22_left_eq : splitChild? row12271Orientation.signs box12271_6_gram21_left 0 0 0 11 (62008987687548) false = box12271_6_gram22_left := by decide +kernel

private def box12271_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram21_left 0 0 0 11 (62008987687548) true).map Grid.toRows)
private def box12271_6_gram22_right : Option (Grid 12) := box12271_6_gram22_rightRows.map Grid.ofRows
private theorem box12271_6_gram22_right_eq : splitChild? row12271Orientation.signs box12271_6_gram21_left 0 0 0 11 (62008987687548) true = box12271_6_gram22_right := by decide +kernel

private theorem box12271_6_gram23_run : box12271_6_gram22_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram22_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram22_left

private def box12271_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram22_left 0 0 3 11 (-167234068039000) false).map Grid.toRows)
private def box12271_6_gram23_left : Option (Grid 12) := box12271_6_gram23_leftRows.map Grid.ofRows
private theorem box12271_6_gram23_left_eq : splitChild? row12271Orientation.signs box12271_6_gram22_left 0 0 3 11 (-167234068039000) false = box12271_6_gram23_left := by decide +kernel

private def box12271_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram22_left 0 0 3 11 (-167234068039000) true).map Grid.toRows)
private def box12271_6_gram23_right : Option (Grid 12) := box12271_6_gram23_rightRows.map Grid.ofRows
private theorem box12271_6_gram23_right_eq : splitChild? row12271Orientation.signs box12271_6_gram22_left 0 0 3 11 (-167234068039000) true = box12271_6_gram23_right := by decide +kernel

private theorem box12271_6_gram24_run : box12271_6_gram23_left.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram23_left :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram23_left

private def box12271_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram23_left 0 0 0 11 (37948163220966) false).map Grid.toRows)
private def box12271_6_gram24_left : Option (Grid 12) := box12271_6_gram24_leftRows.map Grid.ofRows
private theorem box12271_6_gram24_left_eq : splitChild? row12271Orientation.signs box12271_6_gram23_left 0 0 0 11 (37948163220966) false = box12271_6_gram24_left := by decide +kernel

private def box12271_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram23_left 0 0 0 11 (37948163220966) true).map Grid.toRows)
private def box12271_6_gram24_right : Option (Grid 12) := box12271_6_gram24_rightRows.map Grid.ofRows
private theorem box12271_6_gram24_right_eq : splitChild? row12271Orientation.signs box12271_6_gram23_left 0 0 0 11 (37948163220966) true = box12271_6_gram24_right := by decide +kernel

private def box12271_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram24_left.bind (run row12271Orientation.signs 23 0x321021b932b892b6b29682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b0b25050b850b2b130))).map Grid.toRows)
private def box12271_6_gram25_run0 : Option (Grid 12) := box12271_6_gram25_run0Rows.map Grid.ofRows
private theorem box12271_6_gram25_run0_eq : (box12271_6_gram24_left.bind (run row12271Orientation.signs 23 0x321021b932b892b6b29682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b0b25050b850b2b130)) = box12271_6_gram25_run0 := by decide +kernel

private theorem box12271_6_gram25_run : box12271_6_gram24_left.bind (run row12271Orientation.signs 23 0x321021b932b892b6b29682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b0b25050b850b2b130) = box12271_6_gram25_run0 :=
  box12271_6_gram25_run0_eq

def box12271_6_gram25 : Tree 12 := .close 23 0x321021b932b892b6b29682b5b28591b292b182b021b0b12092b682b5b28582b082b5b28582b0b25050b850b2b130
private theorem box12271_6_gram25_checked : box12271_6_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram25_run (by decide +kernel)

private def box12271_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram24_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_6_gram26_run0 : Option (Grid 12) := box12271_6_gram26_run0Rows.map Grid.ofRows
private theorem box12271_6_gram26_run0_eq : (box12271_6_gram24_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_6_gram26_run0 := by decide +kernel

private theorem box12271_6_gram26_run : box12271_6_gram24_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_6_gram26_run0 :=
  box12271_6_gram26_run0_eq

def box12271_6_gram26 : Tree 12 := .close 1 0xb130
private theorem box12271_6_gram26_checked : box12271_6_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram26_run (by decide +kernel)

def box12271_6_gram24 : Tree 12 := .split 0 0x0 0 11 (37948163220966) box12271_6_gram25 box12271_6_gram26
private theorem box12271_6_gram24_checked : box12271_6_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram24_run box12271_6_gram24_left_eq box12271_6_gram24_right_eq box12271_6_gram25_checked box12271_6_gram26_checked

private def box12271_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram23_right.bind (run row12271Orientation.signs 6 0x7083875353b8a3b763b787b3))).map Grid.toRows)
private def box12271_6_gram27_run0 : Option (Grid 12) := box12271_6_gram27_run0Rows.map Grid.ofRows
private theorem box12271_6_gram27_run0_eq : (box12271_6_gram23_right.bind (run row12271Orientation.signs 6 0x7083875353b8a3b763b787b3)) = box12271_6_gram27_run0 := by decide +kernel

private theorem box12271_6_gram27_run : box12271_6_gram23_right.bind (run row12271Orientation.signs 6 0x7083875353b8a3b763b787b3) = box12271_6_gram27_run0 :=
  box12271_6_gram27_run0_eq

private def box12271_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram27_run0 0 0 0 11 (37948163220966) false).map Grid.toRows)
private def box12271_6_gram27_left : Option (Grid 12) := box12271_6_gram27_leftRows.map Grid.ofRows
private theorem box12271_6_gram27_left_eq : splitChild? row12271Orientation.signs box12271_6_gram27_run0 0 0 0 11 (37948163220966) false = box12271_6_gram27_left := by decide +kernel

private def box12271_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram27_run0 0 0 0 11 (37948163220966) true).map Grid.toRows)
private def box12271_6_gram27_right : Option (Grid 12) := box12271_6_gram27_rightRows.map Grid.ofRows
private theorem box12271_6_gram27_right_eq : splitChild? row12271Orientation.signs box12271_6_gram27_run0 0 0 0 11 (37948163220966) true = box12271_6_gram27_right := by decide +kernel

private def box12271_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram27_left.bind (run row12271Orientation.signs 32 0xa194a983a183816393b261b2b19292b1a94186b061b021306320b120321032b892b682b5b285a194a18391b260b282b081b02130b1206120321032b892b682b5b28582b021b0b12082b5b28582b0b25050b850b2b130))).map Grid.toRows)
private def box12271_6_gram28_run0 : Option (Grid 12) := box12271_6_gram28_run0Rows.map Grid.ofRows
private theorem box12271_6_gram28_run0_eq : (box12271_6_gram27_left.bind (run row12271Orientation.signs 32 0xa194a983a183816393b261b2b19292b1a94186b061b021306320b120321032b892b682b5b285a194a18391b260b282b081b02130b1206120321032b892b682b5b28582b021b0b12082b5b28582b0b25050b850b2b130)) = box12271_6_gram28_run0 := by decide +kernel

private def box12271_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram28_run0.bind (run row12271Orientation.signs 11 0xa194a983a183816393b261b2b19292b1a94186b061b0))).map Grid.toRows)
private def box12271_6_gram28_run32 : Option (Grid 12) := box12271_6_gram28_run32Rows.map Grid.ofRows
private theorem box12271_6_gram28_run32_eq : (box12271_6_gram28_run0.bind (run row12271Orientation.signs 11 0xa194a983a183816393b261b2b19292b1a94186b061b0)) = box12271_6_gram28_run32 := by decide +kernel

private theorem box12271_6_gram28_run : box12271_6_gram27_left.bind (run row12271Orientation.signs 43 0xa194a983a183816393b261b2b19292b1a94186b061b021306320b120321032b892b682b5b285a194a18391b260b282b081b02130b1206120321032b892b682b5b28582b021b0b12082b5b28582b0b25050b850b2b130) = box12271_6_gram28_run32 :=
  run_from_eq row12271Orientation.signs 32 11 0xa194a983a183816393b261b2b19292b1a94186b061b021306320b120321032b892b682b5b285a194a18391b260b282b081b02130b1206120321032b892b682b5b28582b021b0b12082b5b28582b0b25050b850b2b130 box12271_6_gram28_run0_eq (box12271_6_gram28_run32_eq)

def box12271_6_gram28 : Tree 12 := .close 43 0xa194a983a183816393b261b2b19292b1a94186b061b021306320b120321032b892b682b5b285a194a18391b260b282b081b02130b1206120321032b892b682b5b28582b021b0b12082b5b28582b0b25050b850b2b130
private theorem box12271_6_gram28_checked : box12271_6_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram28_run (by decide +kernel)

private def box12271_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram27_right.bind (run row12271Orientation.signs 3 0x90b850b8b130))).map Grid.toRows)
private def box12271_6_gram29_run0 : Option (Grid 12) := box12271_6_gram29_run0Rows.map Grid.ofRows
private theorem box12271_6_gram29_run0_eq : (box12271_6_gram27_right.bind (run row12271Orientation.signs 3 0x90b850b8b130)) = box12271_6_gram29_run0 := by decide +kernel

private theorem box12271_6_gram29_run : box12271_6_gram27_right.bind (run row12271Orientation.signs 3 0x90b850b8b130) = box12271_6_gram29_run0 :=
  box12271_6_gram29_run0_eq

private def box12271_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram29_run0 0 0 3 11 (-147664134814979) false).map Grid.toRows)
private def box12271_6_gram29_left : Option (Grid 12) := box12271_6_gram29_leftRows.map Grid.ofRows
private theorem box12271_6_gram29_left_eq : splitChild? row12271Orientation.signs box12271_6_gram29_run0 0 0 3 11 (-147664134814979) false = box12271_6_gram29_left := by decide +kernel

private def box12271_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram29_run0 0 0 3 11 (-147664134814979) true).map Grid.toRows)
private def box12271_6_gram29_right : Option (Grid 12) := box12271_6_gram29_rightRows.map Grid.ofRows
private theorem box12271_6_gram29_right_eq : splitChild? row12271Orientation.signs box12271_6_gram29_run0 0 0 3 11 (-147664134814979) true = box12271_6_gram29_right := by decide +kernel

private def box12271_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram29_left.bind (run row12271Orientation.signs 32 0xb09660b290b1b251904191b051b021b0b296b1a491a4a18390b250b29052605292b140a1b25181b051b021b0512050b8a8b7b1a491a4a0b3a183a08380738753817053b8a8b7a3b787b370b3b130))).map Grid.toRows)
private def box12271_6_gram30_run0 : Option (Grid 12) := box12271_6_gram30_run0Rows.map Grid.ofRows
private theorem box12271_6_gram30_run0_eq : (box12271_6_gram29_left.bind (run row12271Orientation.signs 32 0xb09660b290b1b251904191b051b021b0b296b1a491a4a18390b250b29052605292b140a1b25181b051b021b0512050b8a8b7b1a491a4a0b3a183a08380738753817053b8a8b7a3b787b370b3b130)) = box12271_6_gram30_run0 := by decide +kernel

private def box12271_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram30_run0.bind (run row12271Orientation.signs 7 0xb09660b290b1b251904191b051b0))).map Grid.toRows)
private def box12271_6_gram30_run32 : Option (Grid 12) := box12271_6_gram30_run32Rows.map Grid.ofRows
private theorem box12271_6_gram30_run32_eq : (box12271_6_gram30_run0.bind (run row12271Orientation.signs 7 0xb09660b290b1b251904191b051b0)) = box12271_6_gram30_run32 := by decide +kernel

private theorem box12271_6_gram30_run : box12271_6_gram29_left.bind (run row12271Orientation.signs 39 0xb09660b290b1b251904191b051b021b0b296b1a491a4a18390b250b29052605292b140a1b25181b051b021b0512050b8a8b7b1a491a4a0b3a183a08380738753817053b8a8b7a3b787b370b3b130) = box12271_6_gram30_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0xb09660b290b1b251904191b051b021b0b296b1a491a4a18390b250b29052605292b140a1b25181b051b021b0512050b8a8b7b1a491a4a0b3a183a08380738753817053b8a8b7a3b787b370b3b130 box12271_6_gram30_run0_eq (box12271_6_gram30_run32_eq)

def box12271_6_gram30 : Tree 12 := .close 39 0xb09660b290b1b251904191b051b021b0b296b1a491a4a18390b250b29052605292b140a1b25181b051b021b0512050b8a8b7b1a491a4a0b3a183a08380738753817053b8a8b7a3b787b370b3b130
private theorem box12271_6_gram30_checked : box12271_6_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram30_run (by decide +kernel)

private def box12271_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram29_right.bind (run row12271Orientation.signs 22 0xb91090b691a4a98360529031a8b791a465b3a983b183a1838173875393b863b853b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_6_gram31_run0 : Option (Grid 12) := box12271_6_gram31_run0Rows.map Grid.ofRows
private theorem box12271_6_gram31_run0_eq : (box12271_6_gram29_right.bind (run row12271Orientation.signs 22 0xb91090b691a4a98360529031a8b791a465b3a983b183a1838173875393b863b853b8a8b7a3b793b763b787b3)) = box12271_6_gram31_run0 := by decide +kernel

private theorem box12271_6_gram31_run : box12271_6_gram29_right.bind (run row12271Orientation.signs 22 0xb91090b691a4a98360529031a8b791a465b3a983b183a1838173875393b863b853b8a8b7a3b793b763b787b3) = box12271_6_gram31_run0 :=
  box12271_6_gram31_run0_eq

def box12271_6_gram31 : Tree 12 := .close 22 0xb91090b691a4a98360529031a8b791a465b3a983b183a1838173875393b863b853b8a8b7a3b793b763b787b3
private theorem box12271_6_gram31_checked : box12271_6_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram31_run (by decide +kernel)

def box12271_6_gram29 : Tree 12 := .split 3 0x90b850b8b130 3 11 (-147664134814979) box12271_6_gram30 box12271_6_gram31
private theorem box12271_6_gram29_checked : box12271_6_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram29_run box12271_6_gram29_left_eq box12271_6_gram29_right_eq box12271_6_gram30_checked box12271_6_gram31_checked

def box12271_6_gram27 : Tree 12 := .split 6 0x7083875353b8a3b763b787b3 0 11 (37948163220966) box12271_6_gram28 box12271_6_gram29
private theorem box12271_6_gram27_checked : box12271_6_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram27_run box12271_6_gram27_left_eq box12271_6_gram27_right_eq box12271_6_gram28_checked box12271_6_gram29_checked

def box12271_6_gram23 : Tree 12 := .split 0 0x0 3 11 (-167234068039000) box12271_6_gram24 box12271_6_gram27
private theorem box12271_6_gram23_checked : box12271_6_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram23_run box12271_6_gram23_left_eq box12271_6_gram23_right_eq box12271_6_gram24_checked box12271_6_gram27_checked

private theorem box12271_6_gram32_run : box12271_6_gram22_right.bind (run row12271Orientation.signs 0 0x0) = box12271_6_gram22_right :=
  run_from_zero row12271Orientation.signs 0 box12271_6_gram22_right

private def box12271_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram22_right 0 0 3 11 (-157126871603858) false).map Grid.toRows)
private def box12271_6_gram32_left : Option (Grid 12) := box12271_6_gram32_leftRows.map Grid.ofRows
private theorem box12271_6_gram32_left_eq : splitChild? row12271Orientation.signs box12271_6_gram22_right 0 0 3 11 (-157126871603858) false = box12271_6_gram32_left := by decide +kernel

private def box12271_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram22_right 0 0 3 11 (-157126871603858) true).map Grid.toRows)
private def box12271_6_gram32_right : Option (Grid 12) := box12271_6_gram32_rightRows.map Grid.ofRows
private theorem box12271_6_gram32_right_eq : splitChild? row12271Orientation.signs box12271_6_gram22_right 0 0 3 11 (-157126871603858) true = box12271_6_gram32_right := by decide +kernel

private def box12271_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram32_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_6_gram33_run0 : Option (Grid 12) := box12271_6_gram33_run0Rows.map Grid.ofRows
private theorem box12271_6_gram33_run0_eq : (box12271_6_gram32_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_6_gram33_run0 := by decide +kernel

private theorem box12271_6_gram33_run : box12271_6_gram32_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_6_gram33_run0 :=
  box12271_6_gram33_run0_eq

def box12271_6_gram33 : Tree 12 := .close 1 0xb130
private theorem box12271_6_gram33_checked : box12271_6_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram33_run (by decide +kernel)

private def box12271_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram32_right.bind (run row12271Orientation.signs 13 0xb1a4a183a083817075b8a8b7a5b3a0b3875353b8a3b787b370b3))).map Grid.toRows)
private def box12271_6_gram34_run0 : Option (Grid 12) := box12271_6_gram34_run0Rows.map Grid.ofRows
private theorem box12271_6_gram34_run0_eq : (box12271_6_gram32_right.bind (run row12271Orientation.signs 13 0xb1a4a183a083817075b8a8b7a5b3a0b3875353b8a3b787b370b3)) = box12271_6_gram34_run0 := by decide +kernel

private theorem box12271_6_gram34_run : box12271_6_gram32_right.bind (run row12271Orientation.signs 13 0xb1a4a183a083817075b8a8b7a5b3a0b3875353b8a3b787b370b3) = box12271_6_gram34_run0 :=
  box12271_6_gram34_run0_eq

private def box12271_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram34_run0 0 0 0 11 (86069812154130) false).map Grid.toRows)
private def box12271_6_gram34_left : Option (Grid 12) := box12271_6_gram34_leftRows.map Grid.ofRows
private theorem box12271_6_gram34_left_eq : splitChild? row12271Orientation.signs box12271_6_gram34_run0 0 0 0 11 (86069812154130) false = box12271_6_gram34_left := by decide +kernel

private def box12271_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram34_run0 0 0 0 11 (86069812154130) true).map Grid.toRows)
private def box12271_6_gram34_right : Option (Grid 12) := box12271_6_gram34_rightRows.map Grid.ofRows
private theorem box12271_6_gram34_right_eq : splitChild? row12271Orientation.signs box12271_6_gram34_run0 0 0 0 11 (86069812154130) true = box12271_6_gram34_right := by decide +kernel

private def box12271_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram34_left.bind (run row12271Orientation.signs 19 0x32b882b5b28582a3a273725372512130321032a8a2b582b521b05120b21050b8a2b051b0b130))).map Grid.toRows)
private def box12271_6_gram35_run0 : Option (Grid 12) := box12271_6_gram35_run0Rows.map Grid.ofRows
private theorem box12271_6_gram35_run0_eq : (box12271_6_gram34_left.bind (run row12271Orientation.signs 19 0x32b882b5b28582a3a273725372512130321032a8a2b582b521b05120b21050b8a2b051b0b130)) = box12271_6_gram35_run0 := by decide +kernel

private theorem box12271_6_gram35_run : box12271_6_gram34_left.bind (run row12271Orientation.signs 19 0x32b882b5b28582a3a273725372512130321032a8a2b582b521b05120b21050b8a2b051b0b130) = box12271_6_gram35_run0 :=
  box12271_6_gram35_run0_eq

def box12271_6_gram35 : Tree 12 := .close 19 0x32b882b5b28582a3a273725372512130321032a8a2b582b521b05120b21050b8a2b051b0b130
private theorem box12271_6_gram35_checked : box12271_6_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram35_run (by decide +kernel)

private def box12271_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram34_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_6_gram36_run0 : Option (Grid 12) := box12271_6_gram36_run0Rows.map Grid.ofRows
private theorem box12271_6_gram36_run0_eq : (box12271_6_gram34_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_6_gram36_run0 := by decide +kernel

private theorem box12271_6_gram36_run : box12271_6_gram34_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_6_gram36_run0 :=
  box12271_6_gram36_run0_eq

def box12271_6_gram36 : Tree 12 := .close 1 0xb130
private theorem box12271_6_gram36_checked : box12271_6_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram36_run (by decide +kernel)

def box12271_6_gram34 : Tree 12 := .split 13 0xb1a4a183a083817075b8a8b7a5b3a0b3875353b8a3b787b370b3 0 11 (86069812154130) box12271_6_gram35 box12271_6_gram36
private theorem box12271_6_gram34_checked : box12271_6_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram34_run box12271_6_gram34_left_eq box12271_6_gram34_right_eq box12271_6_gram35_checked box12271_6_gram36_checked

def box12271_6_gram32 : Tree 12 := .split 0 0x0 3 11 (-157126871603858) box12271_6_gram33 box12271_6_gram34
private theorem box12271_6_gram32_checked : box12271_6_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram32_run box12271_6_gram32_left_eq box12271_6_gram32_right_eq box12271_6_gram33_checked box12271_6_gram34_checked

def box12271_6_gram22 : Tree 12 := .split 0 0x0 0 11 (62008987687548) box12271_6_gram23 box12271_6_gram32
private theorem box12271_6_gram22_checked : box12271_6_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram22_run box12271_6_gram22_left_eq box12271_6_gram22_right_eq box12271_6_gram23_checked box12271_6_gram32_checked

private def box12271_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7))).map Grid.toRows)
private def box12271_6_gram37_run0 : Option (Grid 12) := box12271_6_gram37_run0Rows.map Grid.ofRows
private theorem box12271_6_gram37_run0_eq : (box12271_6_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7)) = box12271_6_gram37_run0 := by decide +kernel

private theorem box12271_6_gram37_run : box12271_6_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7) = box12271_6_gram37_run0 :=
  box12271_6_gram37_run0_eq

private def box12271_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram37_run0 0 0 0 11 (62008987687548) false).map Grid.toRows)
private def box12271_6_gram37_left : Option (Grid 12) := box12271_6_gram37_leftRows.map Grid.ofRows
private theorem box12271_6_gram37_left_eq : splitChild? row12271Orientation.signs box12271_6_gram37_run0 0 0 0 11 (62008987687548) false = box12271_6_gram37_left := by decide +kernel

private def box12271_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram37_run0 0 0 0 11 (62008987687548) true).map Grid.toRows)
private def box12271_6_gram37_right : Option (Grid 12) := box12271_6_gram37_rightRows.map Grid.ofRows
private theorem box12271_6_gram37_right_eq : splitChild? row12271Orientation.signs box12271_6_gram37_run0 0 0 0 11 (62008987687548) true = box12271_6_gram37_right := by decide +kernel

private def box12271_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8))).map Grid.toRows)
private def box12271_6_gram38_run0 : Option (Grid 12) := box12271_6_gram38_run0Rows.map Grid.ofRows
private theorem box12271_6_gram38_run0_eq : (box12271_6_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8)) = box12271_6_gram38_run0 := by decide +kernel

private theorem box12271_6_gram38_run : box12271_6_gram37_left.bind (run row12271Orientation.signs 2 0x605250b8) = box12271_6_gram38_run0 :=
  box12271_6_gram38_run0_eq

private def box12271_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram38_run0 0 0 3 11 (-88954335142914) false).map Grid.toRows)
private def box12271_6_gram38_left : Option (Grid 12) := box12271_6_gram38_leftRows.map Grid.ofRows
private theorem box12271_6_gram38_left_eq : splitChild? row12271Orientation.signs box12271_6_gram38_run0 0 0 3 11 (-88954335142914) false = box12271_6_gram38_left := by decide +kernel

private def box12271_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram38_run0 0 0 3 11 (-88954335142914) true).map Grid.toRows)
private def box12271_6_gram38_right : Option (Grid 12) := box12271_6_gram38_rightRows.map Grid.ofRows
private theorem box12271_6_gram38_right_eq : splitChild? row12271Orientation.signs box12271_6_gram38_run0 0 0 3 11 (-88954335142914) true = box12271_6_gram38_right := by decide +kernel

private def box12271_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram38_left.bind (run row12271Orientation.signs 32 0x60b36083635286b032606320321065a7a6b360b3657360522130321063b865a7a6b386b063b03260213063b8605286b0326065a7a5b3605253b8a3b765a7a6b3a5b3))).map Grid.toRows)
private def box12271_6_gram39_run0 : Option (Grid 12) := box12271_6_gram39_run0Rows.map Grid.ofRows
private theorem box12271_6_gram39_run0_eq : (box12271_6_gram38_left.bind (run row12271Orientation.signs 32 0x60b36083635286b032606320321065a7a6b360b3657360522130321063b865a7a6b386b063b03260213063b8605286b0326065a7a5b3605253b8a3b765a7a6b3a5b3)) = box12271_6_gram39_run0 := by decide +kernel

private def box12271_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram39_run0.bind (run row12271Orientation.signs 1 0x60b3))).map Grid.toRows)
private def box12271_6_gram39_run32 : Option (Grid 12) := box12271_6_gram39_run32Rows.map Grid.ofRows
private theorem box12271_6_gram39_run32_eq : (box12271_6_gram39_run0.bind (run row12271Orientation.signs 1 0x60b3)) = box12271_6_gram39_run32 := by decide +kernel

private theorem box12271_6_gram39_run : box12271_6_gram38_left.bind (run row12271Orientation.signs 33 0x60b36083635286b032606320321065a7a6b360b3657360522130321063b865a7a6b386b063b03260213063b8605286b0326065a7a5b3605253b8a3b765a7a6b3a5b3) = box12271_6_gram39_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x60b36083635286b032606320321065a7a6b360b3657360522130321063b865a7a6b386b063b03260213063b8605286b0326065a7a5b3605253b8a3b765a7a6b3a5b3 box12271_6_gram39_run0_eq (box12271_6_gram39_run32_eq)

def box12271_6_gram39 : Tree 12 := .close 33 0x60b36083635286b032606320321065a7a6b360b3657360522130321063b865a7a6b386b063b03260213063b8605286b0326065a7a5b3605253b8a3b765a7a6b3a5b3
private theorem box12271_6_gram39_checked : box12271_6_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram39_run (by decide +kernel)

private def box12271_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7))).map Grid.toRows)
private def box12271_6_gram40_run0 : Option (Grid 12) := box12271_6_gram40_run0Rows.map Grid.ofRows
private theorem box12271_6_gram40_run0_eq : (box12271_6_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7)) = box12271_6_gram40_run0 := by decide +kernel

private theorem box12271_6_gram40_run : box12271_6_gram38_right.bind (run row12271Orientation.signs 3 0xb63063b863b7) = box12271_6_gram40_run0 :=
  box12271_6_gram40_run0_eq

def box12271_6_gram40 : Tree 12 := .close 3 0xb63063b863b7
private theorem box12271_6_gram40_checked : box12271_6_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram40_run (by decide +kernel)

def box12271_6_gram38 : Tree 12 := .split 2 0x605250b8 3 11 (-88954335142914) box12271_6_gram39 box12271_6_gram40
private theorem box12271_6_gram38_checked : box12271_6_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram38_run box12271_6_gram38_left_eq box12271_6_gram38_right_eq box12271_6_gram39_checked box12271_6_gram40_checked

private def box12271_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram37_right.bind (run row12271Orientation.signs 3 0x512050b8b120))).map Grid.toRows)
private def box12271_6_gram41_run0 : Option (Grid 12) := box12271_6_gram41_run0Rows.map Grid.ofRows
private theorem box12271_6_gram41_run0_eq : (box12271_6_gram37_right.bind (run row12271Orientation.signs 3 0x512050b8b120)) = box12271_6_gram41_run0 := by decide +kernel

private theorem box12271_6_gram41_run : box12271_6_gram37_right.bind (run row12271Orientation.signs 3 0x512050b8b120) = box12271_6_gram41_run0 :=
  box12271_6_gram41_run0_eq

private def box12271_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram41_run0 0 0 3 11 (-88954335142914) false).map Grid.toRows)
private def box12271_6_gram41_left : Option (Grid 12) := box12271_6_gram41_leftRows.map Grid.ofRows
private theorem box12271_6_gram41_left_eq : splitChild? row12271Orientation.signs box12271_6_gram41_run0 0 0 3 11 (-88954335142914) false = box12271_6_gram41_left := by decide +kernel

private def box12271_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram41_run0 0 0 3 11 (-88954335142914) true).map Grid.toRows)
private def box12271_6_gram41_right : Option (Grid 12) := box12271_6_gram41_rightRows.map Grid.ofRows
private theorem box12271_6_gram41_right_eq : splitChild? row12271Orientation.signs box12271_6_gram41_run0 0 0 3 11 (-88954335142914) true = box12271_6_gram41_right := by decide +kernel

private def box12271_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_6_gram42_run0 : Option (Grid 12) := box12271_6_gram42_run0Rows.map Grid.ofRows
private theorem box12271_6_gram42_run0_eq : (box12271_6_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3)) = box12271_6_gram42_run0 := by decide +kernel

private theorem box12271_6_gram42_run : box12271_6_gram41_left.bind (run row12271Orientation.signs 6 0x65a7a9b3a5b353b8a3b7a6b3) = box12271_6_gram42_run0 :=
  box12271_6_gram42_run0_eq

private def box12271_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram42_run0 0 0 0 11 (86069812154130) false).map Grid.toRows)
private def box12271_6_gram42_left : Option (Grid 12) := box12271_6_gram42_leftRows.map Grid.ofRows
private theorem box12271_6_gram42_left_eq : splitChild? row12271Orientation.signs box12271_6_gram42_run0 0 0 0 11 (86069812154130) false = box12271_6_gram42_left := by decide +kernel

private def box12271_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram42_run0 0 0 0 11 (86069812154130) true).map Grid.toRows)
private def box12271_6_gram42_right : Option (Grid 12) := box12271_6_gram42_rightRows.map Grid.ofRows
private theorem box12271_6_gram42_right_eq : splitChild? row12271Orientation.signs box12271_6_gram42_run0 0 0 0 11 (86069812154130) true = box12271_6_gram42_right := by decide +kernel

private def box12271_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram42_left.bind (run row12271Orientation.signs 23 0x21b992b691a4a1838163b253635263206120321065a7a6b36573213063203210213032606052321050b821b0b130))).map Grid.toRows)
private def box12271_6_gram43_run0 : Option (Grid 12) := box12271_6_gram43_run0Rows.map Grid.ofRows
private theorem box12271_6_gram43_run0_eq : (box12271_6_gram42_left.bind (run row12271Orientation.signs 23 0x21b992b691a4a1838163b253635263206120321065a7a6b36573213063203210213032606052321050b821b0b130)) = box12271_6_gram43_run0 := by decide +kernel

private theorem box12271_6_gram43_run : box12271_6_gram42_left.bind (run row12271Orientation.signs 23 0x21b992b691a4a1838163b253635263206120321065a7a6b36573213063203210213032606052321050b821b0b130) = box12271_6_gram43_run0 :=
  box12271_6_gram43_run0_eq

def box12271_6_gram43 : Tree 12 := .close 23 0x21b992b691a4a1838163b253635263206120321065a7a6b36573213063203210213032606052321050b821b0b130
private theorem box12271_6_gram43_checked : box12271_6_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram43_run (by decide +kernel)

private def box12271_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram42_right.bind (run row12271Orientation.signs 27 0xa51051bab1a7a1945062a03191b060b9a19490b1903191b090b691a4a1536052903151b0512090b850b891a4a0b3a15351b0b130b120))).map Grid.toRows)
private def box12271_6_gram44_run0 : Option (Grid 12) := box12271_6_gram44_run0Rows.map Grid.ofRows
private theorem box12271_6_gram44_run0_eq : (box12271_6_gram42_right.bind (run row12271Orientation.signs 27 0xa51051bab1a7a1945062a03191b060b9a19490b1903191b090b691a4a1536052903151b0512090b850b891a4a0b3a15351b0b130b120)) = box12271_6_gram44_run0 := by decide +kernel

private theorem box12271_6_gram44_run : box12271_6_gram42_right.bind (run row12271Orientation.signs 27 0xa51051bab1a7a1945062a03191b060b9a19490b1903191b090b691a4a1536052903151b0512090b850b891a4a0b3a15351b0b130b120) = box12271_6_gram44_run0 :=
  box12271_6_gram44_run0_eq

def box12271_6_gram44 : Tree 12 := .close 27 0xa51051bab1a7a1945062a03191b060b9a19490b1903191b090b691a4a1536052903151b0512090b850b891a4a0b3a15351b0b130b120
private theorem box12271_6_gram44_checked : box12271_6_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram44_run (by decide +kernel)

def box12271_6_gram42 : Tree 12 := .split 6 0x65a7a9b3a5b353b8a3b7a6b3 0 11 (86069812154130) box12271_6_gram43 box12271_6_gram44
private theorem box12271_6_gram42_checked : box12271_6_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram42_run box12271_6_gram42_left_eq box12271_6_gram42_right_eq box12271_6_gram43_checked box12271_6_gram44_checked

private def box12271_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a8b7a286a2b582b5b285a375826587b3a6b3a5b375b3b26365b863b8b39886b793b763b787b3))).map Grid.toRows)
private def box12271_6_gram45_run0 : Option (Grid 12) := box12271_6_gram45_run0Rows.map Grid.ofRows
private theorem box12271_6_gram45_run0_eq : (box12271_6_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a8b7a286a2b582b5b285a375826587b3a6b3a5b375b3b26365b863b8b39886b793b763b787b3)) = box12271_6_gram45_run0 := by decide +kernel

private theorem box12271_6_gram45_run : box12271_6_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a8b7a286a2b582b5b285a375826587b3a6b3a5b375b3b26365b863b8b39886b793b763b787b3) = box12271_6_gram45_run0 :=
  box12271_6_gram45_run0_eq

def box12271_6_gram45 : Tree 12 := .close 21 0x312032a8a8b7a286a2b582b5b285a375826587b3a6b3a5b375b3b26365b863b8b39886b793b763b787b3
private theorem box12271_6_gram45_checked : box12271_6_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram45_run (by decide +kernel)

def box12271_6_gram41 : Tree 12 := .split 3 0x512050b8b120 3 11 (-88954335142914) box12271_6_gram42 box12271_6_gram45
private theorem box12271_6_gram41_checked : box12271_6_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram41_run box12271_6_gram41_left_eq box12271_6_gram41_right_eq box12271_6_gram42_checked box12271_6_gram45_checked

def box12271_6_gram37 : Tree 12 := .split 5 0x657393b863b893b763b7 0 11 (62008987687548) box12271_6_gram38 box12271_6_gram41
private theorem box12271_6_gram37_checked : box12271_6_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram37_run box12271_6_gram37_left_eq box12271_6_gram37_right_eq box12271_6_gram38_checked box12271_6_gram41_checked

def box12271_6_gram21 : Tree 12 := .split 0 0x0 3 11 (-128094201590957) box12271_6_gram22 box12271_6_gram37
private theorem box12271_6_gram21_checked : box12271_6_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram21_run box12271_6_gram21_left_eq box12271_6_gram21_right_eq box12271_6_gram22_checked box12271_6_gram37_checked

private def box12271_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120))).map Grid.toRows)
private def box12271_6_gram46_run0 : Option (Grid 12) := box12271_6_gram46_run0Rows.map Grid.ofRows
private theorem box12271_6_gram46_run0_eq : (box12271_6_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120)) = box12271_6_gram46_run0 := by decide +kernel

private theorem box12271_6_gram46_run : box12271_6_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120) = box12271_6_gram46_run0 :=
  box12271_6_gram46_run0_eq

private def box12271_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram46_run0 0 0 0 11 (158252285553878) false).map Grid.toRows)
private def box12271_6_gram46_left : Option (Grid 12) := box12271_6_gram46_leftRows.map Grid.ofRows
private theorem box12271_6_gram46_left_eq : splitChild? row12271Orientation.signs box12271_6_gram46_run0 0 0 0 11 (158252285553878) false = box12271_6_gram46_left := by decide +kernel

private def box12271_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram46_run0 0 0 0 11 (158252285553878) true).map Grid.toRows)
private def box12271_6_gram46_right : Option (Grid 12) := box12271_6_gram46_rightRows.map Grid.ofRows
private theorem box12271_6_gram46_right_eq : splitChild? row12271Orientation.signs box12271_6_gram46_run0 0 0 0 11 (158252285553878) true = box12271_6_gram46_right := by decide +kernel

private def box12271_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram46_left.bind (run row12271Orientation.signs 14 0x903191a4a1839183817070b9a9839783321093b893b721b0b130b310))).map Grid.toRows)
private def box12271_6_gram47_run0 : Option (Grid 12) := box12271_6_gram47_run0Rows.map Grid.ofRows
private theorem box12271_6_gram47_run0_eq : (box12271_6_gram46_left.bind (run row12271Orientation.signs 14 0x903191a4a1839183817070b9a9839783321093b893b721b0b130b310)) = box12271_6_gram47_run0 := by decide +kernel

private theorem box12271_6_gram47_run : box12271_6_gram46_left.bind (run row12271Orientation.signs 14 0x903191a4a1839183817070b9a9839783321093b893b721b0b130b310) = box12271_6_gram47_run0 :=
  box12271_6_gram47_run0_eq

private def box12271_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram47_run0 0 0 3 11 (-87981852404045) false).map Grid.toRows)
private def box12271_6_gram47_left : Option (Grid 12) := box12271_6_gram47_leftRows.map Grid.ofRows
private theorem box12271_6_gram47_left_eq : splitChild? row12271Orientation.signs box12271_6_gram47_run0 0 0 3 11 (-87981852404045) false = box12271_6_gram47_left := by decide +kernel

private def box12271_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_6_gram47_run0 0 0 3 11 (-87981852404045) true).map Grid.toRows)
private def box12271_6_gram47_right : Option (Grid 12) := box12271_6_gram47_rightRows.map Grid.ofRows
private theorem box12271_6_gram47_right_eq : splitChild? row12271Orientation.signs box12271_6_gram47_run0 0 0 3 11 (-87981852404045) true = box12271_6_gram47_right := by decide +kernel

private def box12271_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a2b0b230b130))).map Grid.toRows)
private def box12271_6_gram48_run0 : Option (Grid 12) := box12271_6_gram48_run0Rows.map Grid.ofRows
private theorem box12271_6_gram48_run0_eq : (box12271_6_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a2b0b230b130)) = box12271_6_gram48_run0 := by decide +kernel

private theorem box12271_6_gram48_run : box12271_6_gram47_left.bind (run row12271Orientation.signs 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a2b0b230b130) = box12271_6_gram48_run0 :=
  box12271_6_gram48_run0_eq

def box12271_6_gram48 : Tree 12 := .close 16 0x21b992b882b5b28591a4a9b3a1832130b21032a8a3b7a2b582b5a2b0b230b130
private theorem box12271_6_gram48_checked : box12271_6_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_6_gram48_run (by decide +kernel)

private def box12271_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram47_right.bind (run row12271Orientation.signs 17 0x60736052709190719031917070b997b865b850a886b763b791a4a9b3a8b387b3a5b3))).map Grid.toRows)
private def box12271_6_gram49_run0 : Option (Grid 12) := box12271_6_gram49_run0Rows.map Grid.ofRows
private theorem box12271_6_gram49_run0_eq : (box12271_6_gram47_right.bind (run row12271Orientation.signs 17 0x60736052709190719031917070b997b865b850a886b763b791a4a9b3a8b387b3a5b3)) = box12271_6_gram49_run0 := by decide +kernel

private theorem box12271_6_gram49_run : box12271_6_gram47_right.bind (run row12271Orientation.signs 17 0x60736052709190719031917070b997b865b850a886b763b791a4a9b3a8b387b3a5b3) = box12271_6_gram49_run0 :=
  box12271_6_gram49_run0_eq

def box12271_6_gram49 : Tree 12 := .close 17 0x60736052709190719031917070b997b865b850a886b763b791a4a9b3a8b387b3a5b3
private theorem box12271_6_gram49_checked : box12271_6_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram49_run (by decide +kernel)

def box12271_6_gram47 : Tree 12 := .split 14 0x903191a4a1839183817070b9a9839783321093b893b721b0b130b310 3 11 (-87981852404045) box12271_6_gram48 box12271_6_gram49
private theorem box12271_6_gram47_checked : box12271_6_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box12271_6_gram47_run box12271_6_gram47_left_eq box12271_6_gram47_right_eq box12271_6_gram48_checked box12271_6_gram49_checked

private def box12271_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_6_gram46_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_6_gram50_run0 : Option (Grid 12) := box12271_6_gram50_run0Rows.map Grid.ofRows
private theorem box12271_6_gram50_run0_eq : (box12271_6_gram46_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_6_gram50_run0 := by decide +kernel

private theorem box12271_6_gram50_run : box12271_6_gram46_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_6_gram50_run0 :=
  box12271_6_gram50_run0_eq

def box12271_6_gram50 : Tree 12 := .close 1 0xb130
private theorem box12271_6_gram50_checked : box12271_6_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box12271_6_gram50_run (by decide +kernel)

def box12271_6_gram46 : Tree 12 := .split 4 0xa0b890b887b0b120 0 11 (158252285553878) box12271_6_gram47 box12271_6_gram50
private theorem box12271_6_gram46_checked : box12271_6_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram46_run box12271_6_gram46_left_eq box12271_6_gram46_right_eq box12271_6_gram47_checked box12271_6_gram50_checked

def box12271_6_gram20 : Tree 12 := .split 0 0x0 0 11 (110130636620713) box12271_6_gram21 box12271_6_gram46
private theorem box12271_6_gram20_checked : box12271_6_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_6_gram20_run box12271_6_gram20_left_eq box12271_6_gram20_right_eq box12271_6_gram21_checked box12271_6_gram46_checked

def box12271_6_gram0 : Tree 12 := .split 13 0xb2852130321082b5b2852130321082b5b28521303210b3a8a083 0 11 (13887338754384) box12271_6_gram1 box12271_6_gram20
private theorem box12271_6_gram0_checked : box12271_6_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_6_start = true :=
  Tree.checkToFrom_split_eq box12271_6_gram0_run box12271_6_gram0_left_eq box12271_6_gram0_right_eq box12271_6_gram1_checked box12271_6_gram20_checked

def box12271_6 : CoherenceTree 12 := .box box12271_6_gram0

theorem box12271_6_checked : box12271_6.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12271_6_gram0)
    box12271_6_start_eq box12271_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
