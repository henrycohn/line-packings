module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12271_1_start : Option (Grid 12) := box12271_1_startRows.map Grid.ofRows
private theorem box12271_1_start_eq : (some (angleStart row12271Pattern row12271Cuts (204157319045446, 204526754952379))) = box12271_1_start := by decide +kernel

private def box12271_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28521303210b3a8))).map Grid.toRows)
private def box12271_1_gram0_run0 : Option (Grid 12) := box12271_1_gram0_run0Rows.map Grid.ofRows
private theorem box12271_1_gram0_run0_eq : (box12271_1_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28521303210b3a8)) = box12271_1_gram0_run0 := by decide +kernel

private theorem box12271_1_gram0_run : box12271_1_start.bind (run row12271Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28521303210b3a8) = box12271_1_gram0_run0 :=
  box12271_1_gram0_run0_eq

private def box12271_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_run0 0 0 0 11 (9865374929763) false).map Grid.toRows)
private def box12271_1_gram0_left : Option (Grid 12) := box12271_1_gram0_leftRows.map Grid.ofRows
private theorem box12271_1_gram0_left_eq : splitChild? row12271Orientation.signs box12271_1_gram0_run0 0 0 0 11 (9865374929763) false = box12271_1_gram0_left := by decide +kernel

private def box12271_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_run0 0 0 0 11 (9865374929763) true).map Grid.toRows)
private def box12271_1_gram0_right : Option (Grid 12) := box12271_1_gram0_rightRows.map Grid.ofRows
private theorem box12271_1_gram0_right_eq : splitChild? row12271Orientation.signs box12271_1_gram0_run0 0 0 0 11 (9865374929763) true = box12271_1_gram0_right := by decide +kernel

private theorem box12271_1_gram1_run : box12271_1_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram0_left

private def box12271_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_left 0 0 0 11 (-87465315081545) false).map Grid.toRows)
private def box12271_1_gram1_left : Option (Grid 12) := box12271_1_gram1_leftRows.map Grid.ofRows
private theorem box12271_1_gram1_left_eq : splitChild? row12271Orientation.signs box12271_1_gram0_left 0 0 0 11 (-87465315081545) false = box12271_1_gram1_left := by decide +kernel

private def box12271_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_left 0 0 0 11 (-87465315081545) true).map Grid.toRows)
private def box12271_1_gram1_right : Option (Grid 12) := box12271_1_gram1_rightRows.map Grid.ofRows
private theorem box12271_1_gram1_right_eq : splitChild? row12271Orientation.signs box12271_1_gram0_left 0 0 0 11 (-87465315081545) true = box12271_1_gram1_right := by decide +kernel

private def box12271_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram1_left.bind (run row12271Orientation.signs 1 0xb380))).map Grid.toRows)
private def box12271_1_gram2_run0 : Option (Grid 12) := box12271_1_gram2_run0Rows.map Grid.ofRows
private theorem box12271_1_gram2_run0_eq : (box12271_1_gram1_left.bind (run row12271Orientation.signs 1 0xb380)) = box12271_1_gram2_run0 := by decide +kernel

private theorem box12271_1_gram2_run : box12271_1_gram1_left.bind (run row12271Orientation.signs 1 0xb380) = box12271_1_gram2_run0 :=
  box12271_1_gram2_run0_eq

private def box12271_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram2_run0 0 0 3 11 (-142700717270903) false).map Grid.toRows)
private def box12271_1_gram2_left : Option (Grid 12) := box12271_1_gram2_leftRows.map Grid.ofRows
private theorem box12271_1_gram2_left_eq : splitChild? row12271Orientation.signs box12271_1_gram2_run0 0 0 3 11 (-142700717270903) false = box12271_1_gram2_left := by decide +kernel

private def box12271_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram2_run0 0 0 3 11 (-142700717270903) true).map Grid.toRows)
private def box12271_1_gram2_right : Option (Grid 12) := box12271_1_gram2_rightRows.map Grid.ofRows
private theorem box12271_1_gram2_right_eq : splitChild? row12271Orientation.signs box12271_1_gram2_run0 0 0 3 11 (-142700717270903) true = box12271_1_gram2_right := by decide +kernel

private def box12271_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram2_left.bind (run row12271Orientation.signs 7 0xb130b0737083517353b887b3b183))).map Grid.toRows)
private def box12271_1_gram3_run0 : Option (Grid 12) := box12271_1_gram3_run0Rows.map Grid.ofRows
private theorem box12271_1_gram3_run0_eq : (box12271_1_gram2_left.bind (run row12271Orientation.signs 7 0xb130b0737083517353b887b3b183)) = box12271_1_gram3_run0 := by decide +kernel

private theorem box12271_1_gram3_run : box12271_1_gram2_left.bind (run row12271Orientation.signs 7 0xb130b0737083517353b887b3b183) = box12271_1_gram3_run0 :=
  box12271_1_gram3_run0_eq

private def box12271_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram3_run0 0 0 0 11 (-119149734386927) false).map Grid.toRows)
private def box12271_1_gram3_left : Option (Grid 12) := box12271_1_gram3_leftRows.map Grid.ofRows
private theorem box12271_1_gram3_left_eq : splitChild? row12271Orientation.signs box12271_1_gram3_run0 0 0 0 11 (-119149734386927) false = box12271_1_gram3_left := by decide +kernel

private def box12271_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram3_run0 0 0 0 11 (-119149734386927) true).map Grid.toRows)
private def box12271_1_gram3_right : Option (Grid 12) := box12271_1_gram3_rightRows.map Grid.ofRows
private theorem box12271_1_gram3_right_eq : splitChild? row12271Orientation.signs box12271_1_gram3_run0 0 0 0 11 (-119149734386927) true = box12271_1_gram3_right := by decide +kernel

private def box12271_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210))).map Grid.toRows)
private def box12271_1_gram4_run0 : Option (Grid 12) := box12271_1_gram4_run0Rows.map Grid.ofRows
private theorem box12271_1_gram4_run0_eq : (box12271_1_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210)) = box12271_1_gram4_run0 := by decide +kernel

private theorem box12271_1_gram4_run : box12271_1_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210) = box12271_1_gram4_run0 :=
  box12271_1_gram4_run0_eq

def box12271_1_gram4 : Tree 12 := .close 4 0xb073705350b2b210
private theorem box12271_1_gram4_checked : box12271_1_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram4_run (by decide +kernel)

private def box12271_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram3_right.bind (run row12271Orientation.signs 20 0xb0737051513050b2b25050b2b25050b2b25050b2b25050b2b25050b251b0b25050b850b2b130b210))).map Grid.toRows)
private def box12271_1_gram5_run0 : Option (Grid 12) := box12271_1_gram5_run0Rows.map Grid.ofRows
private theorem box12271_1_gram5_run0_eq : (box12271_1_gram3_right.bind (run row12271Orientation.signs 20 0xb0737051513050b2b25050b2b25050b2b25050b2b25050b2b25050b251b0b25050b850b2b130b210)) = box12271_1_gram5_run0 := by decide +kernel

private theorem box12271_1_gram5_run : box12271_1_gram3_right.bind (run row12271Orientation.signs 20 0xb0737051513050b2b25050b2b25050b2b25050b2b25050b2b25050b251b0b25050b850b2b130b210) = box12271_1_gram5_run0 :=
  box12271_1_gram5_run0_eq

def box12271_1_gram5 : Tree 12 := .close 20 0xb0737051513050b2b25050b2b25050b2b25050b2b25050b2b25050b251b0b25050b850b2b130b210
private theorem box12271_1_gram5_checked : box12271_1_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram5_run (by decide +kernel)

def box12271_1_gram3 : Tree 12 := .split 7 0xb130b0737083517353b887b3b183 0 11 (-119149734386927) box12271_1_gram4 box12271_1_gram5
private theorem box12271_1_gram3_checked : box12271_1_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram3_run box12271_1_gram3_left_eq box12271_1_gram3_right_eq box12271_1_gram4_checked box12271_1_gram5_checked

private def box12271_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram2_right.bind (run row12271Orientation.signs 15 0xa073a053705350b2b210a0b5a5b350b2b380b13053b850b8a3b7b173b073))).map Grid.toRows)
private def box12271_1_gram6_run0 : Option (Grid 12) := box12271_1_gram6_run0Rows.map Grid.ofRows
private theorem box12271_1_gram6_run0_eq : (box12271_1_gram2_right.bind (run row12271Orientation.signs 15 0xa073a053705350b2b210a0b5a5b350b2b380b13053b850b8a3b7b173b073)) = box12271_1_gram6_run0 := by decide +kernel

private theorem box12271_1_gram6_run : box12271_1_gram2_right.bind (run row12271Orientation.signs 15 0xa073a053705350b2b210a0b5a5b350b2b380b13053b850b8a3b7b173b073) = box12271_1_gram6_run0 :=
  box12271_1_gram6_run0_eq

def box12271_1_gram6 : Tree 12 := .close 15 0xa073a053705350b2b210a0b5a5b350b2b380b13053b850b8a3b7b173b073
private theorem box12271_1_gram6_checked : box12271_1_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram6_run (by decide +kernel)

def box12271_1_gram2 : Tree 12 := .split 1 0xb380 3 11 (-142700717270903) box12271_1_gram3 box12271_1_gram6
private theorem box12271_1_gram2_checked : box12271_1_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram2_run box12271_1_gram2_left_eq box12271_1_gram2_right_eq box12271_1_gram3_checked box12271_1_gram6_checked

private theorem box12271_1_gram7_run : box12271_1_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram1_right

private def box12271_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram1_right 0 0 3 11 (-124929373640301) false).map Grid.toRows)
private def box12271_1_gram7_left : Option (Grid 12) := box12271_1_gram7_leftRows.map Grid.ofRows
private theorem box12271_1_gram7_left_eq : splitChild? row12271Orientation.signs box12271_1_gram1_right 0 0 3 11 (-124929373640301) false = box12271_1_gram7_left := by decide +kernel

private def box12271_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram1_right 0 0 3 11 (-124929373640301) true).map Grid.toRows)
private def box12271_1_gram7_right : Option (Grid 12) := box12271_1_gram7_rightRows.map Grid.ofRows
private theorem box12271_1_gram7_right_eq : splitChild? row12271Orientation.signs box12271_1_gram1_right 0 0 3 11 (-124929373640301) true = box12271_1_gram7_right := by decide +kernel

private def box12271_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram7_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_1_gram8_run0 : Option (Grid 12) := box12271_1_gram8_run0Rows.map Grid.ofRows
private theorem box12271_1_gram8_run0_eq : (box12271_1_gram7_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_1_gram8_run0 := by decide +kernel

private theorem box12271_1_gram8_run : box12271_1_gram7_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_1_gram8_run0 :=
  box12271_1_gram8_run0_eq

private def box12271_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram8_run0 0 0 0 11 (-38799970075891) false).map Grid.toRows)
private def box12271_1_gram8_left : Option (Grid 12) := box12271_1_gram8_leftRows.map Grid.ofRows
private theorem box12271_1_gram8_left_eq : splitChild? row12271Orientation.signs box12271_1_gram8_run0 0 0 0 11 (-38799970075891) false = box12271_1_gram8_left := by decide +kernel

private def box12271_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram8_run0 0 0 0 11 (-38799970075891) true).map Grid.toRows)
private def box12271_1_gram8_right : Option (Grid 12) := box12271_1_gram8_rightRows.map Grid.ofRows
private theorem box12271_1_gram8_right_eq : splitChild? row12271Orientation.signs box12271_1_gram8_run0 0 0 0 11 (-38799970075891) true = box12271_1_gram8_right := by decide +kernel

private def box12271_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram8_left.bind (run row12271Orientation.signs 24 0x70b850b2b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8))).map Grid.toRows)
private def box12271_1_gram9_run0 : Option (Grid 12) := box12271_1_gram9_run0Rows.map Grid.ofRows
private theorem box12271_1_gram9_run0_eq : (box12271_1_gram8_left.bind (run row12271Orientation.signs 24 0x70b850b2b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8)) = box12271_1_gram9_run0 := by decide +kernel

private theorem box12271_1_gram9_run : box12271_1_gram8_left.bind (run row12271Orientation.signs 24 0x70b850b2b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8) = box12271_1_gram9_run0 :=
  box12271_1_gram9_run0_eq

private def box12271_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram9_run0 0 0 3 11 (-164728064296340) false).map Grid.toRows)
private def box12271_1_gram9_left : Option (Grid 12) := box12271_1_gram9_leftRows.map Grid.ofRows
private theorem box12271_1_gram9_left_eq : splitChild? row12271Orientation.signs box12271_1_gram9_run0 0 0 3 11 (-164728064296340) false = box12271_1_gram9_left := by decide +kernel

private def box12271_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram9_run0 0 0 3 11 (-164728064296340) true).map Grid.toRows)
private def box12271_1_gram9_right : Option (Grid 12) := box12271_1_gram9_rightRows.map Grid.ofRows
private theorem box12271_1_gram9_right_eq : splitChild? row12271Orientation.signs box12271_1_gram9_run0 0 0 3 11 (-164728064296340) true = box12271_1_gram9_right := by decide +kernel

private def box12271_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram9_left.bind (run row12271Orientation.signs 24 0x70838753805282b0b250753050b882b580a3a073705350b2b052b25053b8a3b7a08787b3a0b370b3b073507350b2b250))).map Grid.toRows)
private def box12271_1_gram10_run0 : Option (Grid 12) := box12271_1_gram10_run0Rows.map Grid.ofRows
private theorem box12271_1_gram10_run0_eq : (box12271_1_gram9_left.bind (run row12271Orientation.signs 24 0x70838753805282b0b250753050b882b580a3a073705350b2b052b25053b8a3b7a08787b3a0b370b3b073507350b2b250)) = box12271_1_gram10_run0 := by decide +kernel

private theorem box12271_1_gram10_run : box12271_1_gram9_left.bind (run row12271Orientation.signs 24 0x70838753805282b0b250753050b882b580a3a073705350b2b052b25053b8a3b7a08787b3a0b370b3b073507350b2b250) = box12271_1_gram10_run0 :=
  box12271_1_gram10_run0_eq

def box12271_1_gram10 : Tree 12 := .close 24 0x70838753805282b0b250753050b882b580a3a073705350b2b052b25053b8a3b7a08787b3a0b370b3b073507350b2b250
private theorem box12271_1_gram10_checked : box12271_1_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram10_run (by decide +kernel)

private def box12271_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram9_right.bind (run row12271Orientation.signs 6 0x30b880b5b073507350b2b250))).map Grid.toRows)
private def box12271_1_gram11_run0 : Option (Grid 12) := box12271_1_gram11_run0Rows.map Grid.ofRows
private theorem box12271_1_gram11_run0_eq : (box12271_1_gram9_right.bind (run row12271Orientation.signs 6 0x30b880b5b073507350b2b250)) = box12271_1_gram11_run0 := by decide +kernel

private theorem box12271_1_gram11_run : box12271_1_gram9_right.bind (run row12271Orientation.signs 6 0x30b880b5b073507350b2b250) = box12271_1_gram11_run0 :=
  box12271_1_gram11_run0_eq

def box12271_1_gram11 : Tree 12 := .close 6 0x30b880b5b073507350b2b250
private theorem box12271_1_gram11_checked : box12271_1_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram11_run (by decide +kernel)

def box12271_1_gram9 : Tree 12 := .split 24 0x70b850b2b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8b05250b8 3 11 (-164728064296340) box12271_1_gram10 box12271_1_gram11
private theorem box12271_1_gram9_checked : box12271_1_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram9_run box12271_1_gram9_left_eq box12271_1_gram9_right_eq box12271_1_gram10_checked box12271_1_gram11_checked

private def box12271_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram8_right.bind (run row12271Orientation.signs 28 0x1083816381b261b280b2b192b082b13286b082b02130b1206120321032b892b682b5b28560b282b0213032b882b5b28582b0b25050b850b2))).map Grid.toRows)
private def box12271_1_gram12_run0 : Option (Grid 12) := box12271_1_gram12_run0Rows.map Grid.ofRows
private theorem box12271_1_gram12_run0_eq : (box12271_1_gram8_right.bind (run row12271Orientation.signs 28 0x1083816381b261b280b2b192b082b13286b082b02130b1206120321032b892b682b5b28560b282b0213032b882b5b28582b0b25050b850b2)) = box12271_1_gram12_run0 := by decide +kernel

private theorem box12271_1_gram12_run : box12271_1_gram8_right.bind (run row12271Orientation.signs 28 0x1083816381b261b280b2b192b082b13286b082b02130b1206120321032b892b682b5b28560b282b0213032b882b5b28582b0b25050b850b2) = box12271_1_gram12_run0 :=
  box12271_1_gram12_run0_eq

def box12271_1_gram12 : Tree 12 := .close 28 0x1083816381b261b280b2b192b082b13286b082b02130b1206120321032b892b682b5b28560b282b0213032b882b5b28582b0b25050b850b2
private theorem box12271_1_gram12_checked : box12271_1_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram12_run (by decide +kernel)

def box12271_1_gram8 : Tree 12 := .split 1 0x8753 0 11 (-38799970075891) box12271_1_gram9 box12271_1_gram12
private theorem box12271_1_gram8_checked : box12271_1_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram8_run box12271_1_gram8_left_eq box12271_1_gram8_right_eq box12271_1_gram9_checked box12271_1_gram12_checked

private def box12271_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram7_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3))).map Grid.toRows)
private def box12271_1_gram13_run0 : Option (Grid 12) := box12271_1_gram13_run0Rows.map Grid.ofRows
private theorem box12271_1_gram13_run0_eq : (box12271_1_gram7_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3)) = box12271_1_gram13_run0 := by decide +kernel

private theorem box12271_1_gram13_run : box12271_1_gram7_right.bind (run row12271Orientation.signs 12 0x607370535062605260b365736073507363b870b863b787b3) = box12271_1_gram13_run0 :=
  box12271_1_gram13_run0_eq

def box12271_1_gram13 : Tree 12 := .close 12 0x607370535062605260b365736073507363b870b863b787b3
private theorem box12271_1_gram13_checked : box12271_1_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram13_run (by decide +kernel)

def box12271_1_gram7 : Tree 12 := .split 0 0x0 3 11 (-124929373640301) box12271_1_gram8 box12271_1_gram13
private theorem box12271_1_gram7_checked : box12271_1_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram7_run box12271_1_gram7_left_eq box12271_1_gram7_right_eq box12271_1_gram8_checked box12271_1_gram13_checked

def box12271_1_gram1 : Tree 12 := .split 0 0x0 0 11 (-87465315081545) box12271_1_gram2 box12271_1_gram7
private theorem box12271_1_gram1_checked : box12271_1_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram1_run box12271_1_gram1_left_eq box12271_1_gram1_right_eq box12271_1_gram2_checked box12271_1_gram7_checked

private theorem box12271_1_gram14_run : box12271_1_gram0_right.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram0_right :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram0_right

private def box12271_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_right 0 0 0 11 (107196064941071) false).map Grid.toRows)
private def box12271_1_gram14_left : Option (Grid 12) := box12271_1_gram14_leftRows.map Grid.ofRows
private theorem box12271_1_gram14_left_eq : splitChild? row12271Orientation.signs box12271_1_gram0_right 0 0 0 11 (107196064941071) false = box12271_1_gram14_left := by decide +kernel

private def box12271_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram0_right 0 0 0 11 (107196064941071) true).map Grid.toRows)
private def box12271_1_gram14_right : Option (Grid 12) := box12271_1_gram14_rightRows.map Grid.ofRows
private theorem box12271_1_gram14_right_eq : splitChild? row12271Orientation.signs box12271_1_gram0_right 0 0 0 11 (107196064941071) true = box12271_1_gram14_right := by decide +kernel

private theorem box12271_1_gram15_run : box12271_1_gram14_left.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram14_left :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram14_left

private def box12271_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram14_left 0 0 3 11 (-124929373640301) false).map Grid.toRows)
private def box12271_1_gram15_left : Option (Grid 12) := box12271_1_gram15_leftRows.map Grid.ofRows
private theorem box12271_1_gram15_left_eq : splitChild? row12271Orientation.signs box12271_1_gram14_left 0 0 3 11 (-124929373640301) false = box12271_1_gram15_left := by decide +kernel

private def box12271_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram14_left 0 0 3 11 (-124929373640301) true).map Grid.toRows)
private def box12271_1_gram15_right : Option (Grid 12) := box12271_1_gram15_rightRows.map Grid.ofRows
private theorem box12271_1_gram15_right_eq : splitChild? row12271Orientation.signs box12271_1_gram14_left 0 0 3 11 (-124929373640301) true = box12271_1_gram15_right := by decide +kernel

private theorem box12271_1_gram16_run : box12271_1_gram15_left.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram15_left :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram15_left

private def box12271_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram15_left 0 0 0 11 (58530719935417) false).map Grid.toRows)
private def box12271_1_gram16_left : Option (Grid 12) := box12271_1_gram16_leftRows.map Grid.ofRows
private theorem box12271_1_gram16_left_eq : splitChild? row12271Orientation.signs box12271_1_gram15_left 0 0 0 11 (58530719935417) false = box12271_1_gram16_left := by decide +kernel

private def box12271_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram15_left 0 0 0 11 (58530719935417) true).map Grid.toRows)
private def box12271_1_gram16_right : Option (Grid 12) := box12271_1_gram16_rightRows.map Grid.ofRows
private theorem box12271_1_gram16_right_eq : splitChild? row12271Orientation.signs box12271_1_gram15_left 0 0 0 11 (58530719935417) true = box12271_1_gram16_right := by decide +kernel

private theorem box12271_1_gram17_run : box12271_1_gram16_left.bind (run row12271Orientation.signs 0 0x0) = box12271_1_gram16_left :=
  run_from_zero row12271Orientation.signs 0 box12271_1_gram16_left

private def box12271_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram16_left 0 0 3 11 (-164728064296340) false).map Grid.toRows)
private def box12271_1_gram17_left : Option (Grid 12) := box12271_1_gram17_leftRows.map Grid.ofRows
private theorem box12271_1_gram17_left_eq : splitChild? row12271Orientation.signs box12271_1_gram16_left 0 0 3 11 (-164728064296340) false = box12271_1_gram17_left := by decide +kernel

private def box12271_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram16_left 0 0 3 11 (-164728064296340) true).map Grid.toRows)
private def box12271_1_gram17_right : Option (Grid 12) := box12271_1_gram17_rightRows.map Grid.ofRows
private theorem box12271_1_gram17_right_eq : splitChild? row12271Orientation.signs box12271_1_gram16_left 0 0 3 11 (-164728064296340) true = box12271_1_gram17_right := by decide +kernel

private def box12271_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram17_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3))).map Grid.toRows)
private def box12271_1_gram18_run0 : Option (Grid 12) := box12271_1_gram18_run0Rows.map Grid.ofRows
private theorem box12271_1_gram18_run0_eq : (box12271_1_gram17_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3)) = box12271_1_gram18_run0 := by decide +kernel

private theorem box12271_1_gram18_run : box12271_1_gram17_left.bind (run row12271Orientation.signs 4 0xb1838173a3b787b3) = box12271_1_gram18_run0 :=
  box12271_1_gram18_run0_eq

private def box12271_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram18_run0 0 0 0 11 (34198047432590) false).map Grid.toRows)
private def box12271_1_gram18_left : Option (Grid 12) := box12271_1_gram18_leftRows.map Grid.ofRows
private theorem box12271_1_gram18_left_eq : splitChild? row12271Orientation.signs box12271_1_gram18_run0 0 0 0 11 (34198047432590) false = box12271_1_gram18_left := by decide +kernel

private def box12271_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram18_run0 0 0 0 11 (34198047432590) true).map Grid.toRows)
private def box12271_1_gram18_right : Option (Grid 12) := box12271_1_gram18_rightRows.map Grid.ofRows
private theorem box12271_1_gram18_right_eq : splitChild? row12271Orientation.signs box12271_1_gram18_run0 0 0 0 11 (34198047432590) true = box12271_1_gram18_right := by decide +kernel

private def box12271_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram18_left.bind (run row12271Orientation.signs 15 0x21b992b6b28591a4a18382b081b021b0b25050b8b1a4a18350b281b0b130))).map Grid.toRows)
private def box12271_1_gram19_run0 : Option (Grid 12) := box12271_1_gram19_run0Rows.map Grid.ofRows
private theorem box12271_1_gram19_run0_eq : (box12271_1_gram18_left.bind (run row12271Orientation.signs 15 0x21b992b6b28591a4a18382b081b021b0b25050b8b1a4a18350b281b0b130)) = box12271_1_gram19_run0 := by decide +kernel

private theorem box12271_1_gram19_run : box12271_1_gram18_left.bind (run row12271Orientation.signs 15 0x21b992b6b28591a4a18382b081b021b0b25050b8b1a4a18350b281b0b130) = box12271_1_gram19_run0 :=
  box12271_1_gram19_run0_eq

def box12271_1_gram19 : Tree 12 := .close 15 0x21b992b6b28591a4a18382b081b021b0b25050b8b1a4a18350b281b0b130
private theorem box12271_1_gram19_checked : box12271_1_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram19_run (by decide +kernel)

private def box12271_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram18_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130))).map Grid.toRows)
private def box12271_1_gram20_run0 : Option (Grid 12) := box12271_1_gram20_run0Rows.map Grid.ofRows
private theorem box12271_1_gram20_run0_eq : (box12271_1_gram18_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130)) = box12271_1_gram20_run0 := by decide +kernel

private theorem box12271_1_gram20_run : box12271_1_gram18_right.bind (run row12271Orientation.signs 6 0x10b3b052b21050b821b0b130) = box12271_1_gram20_run0 :=
  box12271_1_gram20_run0_eq

def box12271_1_gram20 : Tree 12 := .close 6 0x10b3b052b21050b821b0b130
private theorem box12271_1_gram20_checked : box12271_1_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram20_run (by decide +kernel)

def box12271_1_gram18 : Tree 12 := .split 4 0xb1838173a3b787b3 0 11 (34198047432590) box12271_1_gram19 box12271_1_gram20
private theorem box12271_1_gram18_checked : box12271_1_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram18_run box12271_1_gram18_left_eq box12271_1_gram18_right_eq box12271_1_gram19_checked box12271_1_gram20_checked

private def box12271_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram17_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_1_gram21_run0 : Option (Grid 12) := box12271_1_gram21_run0Rows.map Grid.ofRows
private theorem box12271_1_gram21_run0_eq : (box12271_1_gram17_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3)) = box12271_1_gram21_run0 := by decide +kernel

private theorem box12271_1_gram21_run : box12271_1_gram17_right.bind (run row12271Orientation.signs 6 0xb1838173875353b8a3b787b3) = box12271_1_gram21_run0 :=
  box12271_1_gram21_run0_eq

private def box12271_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram21_run0 0 0 0 11 (34198047432590) false).map Grid.toRows)
private def box12271_1_gram21_left : Option (Grid 12) := box12271_1_gram21_leftRows.map Grid.ofRows
private theorem box12271_1_gram21_left_eq : splitChild? row12271Orientation.signs box12271_1_gram21_run0 0 0 0 11 (34198047432590) false = box12271_1_gram21_left := by decide +kernel

private def box12271_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram21_run0 0 0 0 11 (34198047432590) true).map Grid.toRows)
private def box12271_1_gram21_right : Option (Grid 12) := box12271_1_gram21_rightRows.map Grid.ofRows
private theorem box12271_1_gram21_right_eq : splitChild? row12271Orientation.signs box12271_1_gram21_run0 0 0 0 11 (34198047432590) true = box12271_1_gram21_right := by decide +kernel

private def box12271_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram21_left.bind (run row12271Orientation.signs 22 0xa194a983a18393b291b281b2b192b92182b02130b120321032b892b682b5b28582b021b0b25050b850b2b130))).map Grid.toRows)
private def box12271_1_gram22_run0 : Option (Grid 12) := box12271_1_gram22_run0Rows.map Grid.ofRows
private theorem box12271_1_gram22_run0_eq : (box12271_1_gram21_left.bind (run row12271Orientation.signs 22 0xa194a983a18393b291b281b2b192b92182b02130b120321032b892b682b5b28582b021b0b25050b850b2b130)) = box12271_1_gram22_run0 := by decide +kernel

private theorem box12271_1_gram22_run : box12271_1_gram21_left.bind (run row12271Orientation.signs 22 0xa194a983a18393b291b281b2b192b92182b02130b120321032b892b682b5b28582b021b0b25050b850b2b130) = box12271_1_gram22_run0 :=
  box12271_1_gram22_run0_eq

def box12271_1_gram22 : Tree 12 := .close 22 0xa194a983a18393b291b281b2b192b92182b02130b120321032b892b682b5b28582b021b0b25050b850b2b130
private theorem box12271_1_gram22_checked : box12271_1_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram22_run (by decide +kernel)

private def box12271_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram21_right.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_1_gram23_run0 : Option (Grid 12) := box12271_1_gram23_run0Rows.map Grid.ofRows
private theorem box12271_1_gram23_run0_eq : (box12271_1_gram21_right.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_1_gram23_run0 := by decide +kernel

private theorem box12271_1_gram23_run : box12271_1_gram21_right.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_1_gram23_run0 :=
  box12271_1_gram23_run0_eq

private def box12271_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram23_run0 0 0 3 11 (-144828718968321) false).map Grid.toRows)
private def box12271_1_gram23_left : Option (Grid 12) := box12271_1_gram23_leftRows.map Grid.ofRows
private theorem box12271_1_gram23_left_eq : splitChild? row12271Orientation.signs box12271_1_gram23_run0 0 0 3 11 (-144828718968321) false = box12271_1_gram23_left := by decide +kernel

private def box12271_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram23_run0 0 0 3 11 (-144828718968321) true).map Grid.toRows)
private def box12271_1_gram23_right : Option (Grid 12) := box12271_1_gram23_rightRows.map Grid.ofRows
private theorem box12271_1_gram23_right_eq : splitChild? row12271Orientation.signs box12271_1_gram23_run0 0 0 3 11 (-144828718968321) true = box12271_1_gram23_right := by decide +kernel

private def box12271_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram23_left.bind (run row12271Orientation.signs 29 0x21b992b6b285b1a491a4a18382b081b021b082b5b285b1a482a3a183a27381737253725151b0321075b853b8a8b7a3b7a2b587b3a5b321b0b130))).map Grid.toRows)
private def box12271_1_gram24_run0 : Option (Grid 12) := box12271_1_gram24_run0Rows.map Grid.ofRows
private theorem box12271_1_gram24_run0_eq : (box12271_1_gram23_left.bind (run row12271Orientation.signs 29 0x21b992b6b285b1a491a4a18382b081b021b082b5b285b1a482a3a183a27381737253725151b0321075b853b8a8b7a3b7a2b587b3a5b321b0b130)) = box12271_1_gram24_run0 := by decide +kernel

private theorem box12271_1_gram24_run : box12271_1_gram23_left.bind (run row12271Orientation.signs 29 0x21b992b6b285b1a491a4a18382b081b021b082b5b285b1a482a3a183a27381737253725151b0321075b853b8a8b7a3b7a2b587b3a5b321b0b130) = box12271_1_gram24_run0 :=
  box12271_1_gram24_run0_eq

def box12271_1_gram24 : Tree 12 := .close 29 0x21b992b6b285b1a491a4a18382b081b021b082b5b285b1a482a3a183a27381737253725151b0321075b853b8a8b7a3b7a2b587b3a5b321b0b130
private theorem box12271_1_gram24_checked : box12271_1_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram24_run (by decide +kernel)

private def box12271_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram23_right.bind (run row12271Orientation.signs 18 0xb096605290b1903191a4a983b183a1836573817375b893b863b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_1_gram25_run0 : Option (Grid 12) := box12271_1_gram25_run0Rows.map Grid.ofRows
private theorem box12271_1_gram25_run0_eq : (box12271_1_gram23_right.bind (run row12271Orientation.signs 18 0xb096605290b1903191a4a983b183a1836573817375b893b863b8a8b7a3b793b763b787b3)) = box12271_1_gram25_run0 := by decide +kernel

private theorem box12271_1_gram25_run : box12271_1_gram23_right.bind (run row12271Orientation.signs 18 0xb096605290b1903191a4a983b183a1836573817375b893b863b8a8b7a3b793b763b787b3) = box12271_1_gram25_run0 :=
  box12271_1_gram25_run0_eq

def box12271_1_gram25 : Tree 12 := .close 18 0xb096605290b1903191a4a983b183a1836573817375b893b863b8a8b7a3b793b763b787b3
private theorem box12271_1_gram25_checked : box12271_1_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram25_run (by decide +kernel)

def box12271_1_gram23 : Tree 12 := .split 3 0x512050b8b130 3 11 (-144828718968321) box12271_1_gram24 box12271_1_gram25
private theorem box12271_1_gram23_checked : box12271_1_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram23_run box12271_1_gram23_left_eq box12271_1_gram23_right_eq box12271_1_gram24_checked box12271_1_gram25_checked

def box12271_1_gram21 : Tree 12 := .split 6 0xb1838173875353b8a3b787b3 0 11 (34198047432590) box12271_1_gram22 box12271_1_gram23
private theorem box12271_1_gram21_checked : box12271_1_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram21_run box12271_1_gram21_left_eq box12271_1_gram21_right_eq box12271_1_gram22_checked box12271_1_gram23_checked

def box12271_1_gram17 : Tree 12 := .split 0 0x0 3 11 (-164728064296340) box12271_1_gram18 box12271_1_gram21
private theorem box12271_1_gram17_checked : box12271_1_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram17_run box12271_1_gram17_left_eq box12271_1_gram17_right_eq box12271_1_gram18_checked box12271_1_gram21_checked

private def box12271_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram16_right.bind (run row12271Orientation.signs 3 0x512050b8b120))).map Grid.toRows)
private def box12271_1_gram26_run0 : Option (Grid 12) := box12271_1_gram26_run0Rows.map Grid.ofRows
private theorem box12271_1_gram26_run0_eq : (box12271_1_gram16_right.bind (run row12271Orientation.signs 3 0x512050b8b120)) = box12271_1_gram26_run0 := by decide +kernel

private theorem box12271_1_gram26_run : box12271_1_gram16_right.bind (run row12271Orientation.signs 3 0x512050b8b120) = box12271_1_gram26_run0 :=
  box12271_1_gram26_run0_eq

private def box12271_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram26_run0 0 0 3 11 (-158096880126787) false).map Grid.toRows)
private def box12271_1_gram26_left : Option (Grid 12) := box12271_1_gram26_leftRows.map Grid.ofRows
private theorem box12271_1_gram26_left_eq : splitChild? row12271Orientation.signs box12271_1_gram26_run0 0 0 3 11 (-158096880126787) false = box12271_1_gram26_left := by decide +kernel

private def box12271_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram26_run0 0 0 3 11 (-158096880126787) true).map Grid.toRows)
private def box12271_1_gram26_right : Option (Grid 12) := box12271_1_gram26_rightRows.map Grid.ofRows
private theorem box12271_1_gram26_right_eq : splitChild? row12271Orientation.signs box12271_1_gram26_run0 0 0 3 11 (-158096880126787) true = box12271_1_gram26_right := by decide +kernel

private def box12271_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram26_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_1_gram27_run0 : Option (Grid 12) := box12271_1_gram27_run0Rows.map Grid.ofRows
private theorem box12271_1_gram27_run0_eq : (box12271_1_gram26_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_1_gram27_run0 := by decide +kernel

private theorem box12271_1_gram27_run : box12271_1_gram26_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_1_gram27_run0 :=
  box12271_1_gram27_run0_eq

def box12271_1_gram27 : Tree 12 := .close 1 0xb130
private theorem box12271_1_gram27_checked : box12271_1_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram27_run (by decide +kernel)

private def box12271_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram26_right.bind (run row12271Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box12271_1_gram28_run0 : Option (Grid 12) := box12271_1_gram28_run0Rows.map Grid.ofRows
private theorem box12271_1_gram28_run0_eq : (box12271_1_gram26_right.bind (run row12271Orientation.signs 1 0xa3b7)) = box12271_1_gram28_run0 := by decide +kernel

private theorem box12271_1_gram28_run : box12271_1_gram26_right.bind (run row12271Orientation.signs 1 0xa3b7) = box12271_1_gram28_run0 :=
  box12271_1_gram28_run0_eq

private def box12271_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram28_run0 0 0 0 11 (82863392438244) false).map Grid.toRows)
private def box12271_1_gram28_left : Option (Grid 12) := box12271_1_gram28_leftRows.map Grid.ofRows
private theorem box12271_1_gram28_left_eq : splitChild? row12271Orientation.signs box12271_1_gram28_run0 0 0 0 11 (82863392438244) false = box12271_1_gram28_left := by decide +kernel

private def box12271_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram28_run0 0 0 0 11 (82863392438244) true).map Grid.toRows)
private def box12271_1_gram28_right : Option (Grid 12) := box12271_1_gram28_rightRows.map Grid.ofRows
private theorem box12271_1_gram28_right_eq : splitChild? row12271Orientation.signs box12271_1_gram28_run0 0 0 0 11 (82863392438244) true = box12271_1_gram28_right := by decide +kernel

private def box12271_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram28_left.bind (run row12271Orientation.signs 5 0x5120321050b821b0b130))).map Grid.toRows)
private def box12271_1_gram29_run0 : Option (Grid 12) := box12271_1_gram29_run0Rows.map Grid.ofRows
private theorem box12271_1_gram29_run0_eq : (box12271_1_gram28_left.bind (run row12271Orientation.signs 5 0x5120321050b821b0b130)) = box12271_1_gram29_run0 := by decide +kernel

private theorem box12271_1_gram29_run : box12271_1_gram28_left.bind (run row12271Orientation.signs 5 0x5120321050b821b0b130) = box12271_1_gram29_run0 :=
  box12271_1_gram29_run0_eq

private def box12271_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram29_run0 0 0 3 11 (-141513126883544) false).map Grid.toRows)
private def box12271_1_gram29_left : Option (Grid 12) := box12271_1_gram29_leftRows.map Grid.ofRows
private theorem box12271_1_gram29_left_eq : splitChild? row12271Orientation.signs box12271_1_gram29_run0 0 0 3 11 (-141513126883544) false = box12271_1_gram29_left := by decide +kernel

private def box12271_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram29_run0 0 0 3 11 (-141513126883544) true).map Grid.toRows)
private def box12271_1_gram29_right : Option (Grid 12) := box12271_1_gram29_rightRows.map Grid.ofRows
private theorem box12271_1_gram29_right_eq : splitChild? row12271Orientation.signs box12271_1_gram29_run0 0 0 3 11 (-141513126883544) true = box12271_1_gram29_right := by decide +kernel

private def box12271_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram29_left.bind (run row12271Orientation.signs 14 0xb15251322130b21053b832a8a3b7a2b582b5a273725151b0b230b130))).map Grid.toRows)
private def box12271_1_gram30_run0 : Option (Grid 12) := box12271_1_gram30_run0Rows.map Grid.ofRows
private theorem box12271_1_gram30_run0_eq : (box12271_1_gram29_left.bind (run row12271Orientation.signs 14 0xb15251322130b21053b832a8a3b7a2b582b5a273725151b0b230b130)) = box12271_1_gram30_run0 := by decide +kernel

private theorem box12271_1_gram30_run : box12271_1_gram29_left.bind (run row12271Orientation.signs 14 0xb15251322130b21053b832a8a3b7a2b582b5a273725151b0b230b130) = box12271_1_gram30_run0 :=
  box12271_1_gram30_run0_eq

def box12271_1_gram30 : Tree 12 := .close 14 0xb15251322130b21053b832a8a3b7a2b582b5a273725151b0b230b130
private theorem box12271_1_gram30_checked : box12271_1_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram30_run (by decide +kernel)

private def box12271_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram29_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a183a2737253a2b0817075b893b853b8a8b787b3a0b370b3))).map Grid.toRows)
private def box12271_1_gram31_run0 : Option (Grid 12) := box12271_1_gram31_run0Rows.map Grid.ofRows
private theorem box12271_1_gram31_run0_eq : (box12271_1_gram29_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a183a2737253a2b0817075b893b853b8a8b787b3a0b370b3)) = box12271_1_gram31_run0 := by decide +kernel

private theorem box12271_1_gram31_run : box12271_1_gram29_right.bind (run row12271Orientation.signs 18 0x21b992b6b28591a482a3a983a183a2737253a2b0817075b893b853b8a8b787b3a0b370b3) = box12271_1_gram31_run0 :=
  box12271_1_gram31_run0_eq

def box12271_1_gram31 : Tree 12 := .close 18 0x21b992b6b28591a482a3a983a183a2737253a2b0817075b893b853b8a8b787b3a0b370b3
private theorem box12271_1_gram31_checked : box12271_1_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram31_run (by decide +kernel)

def box12271_1_gram29 : Tree 12 := .split 5 0x5120321050b821b0b130 3 11 (-141513126883544) box12271_1_gram30 box12271_1_gram31
private theorem box12271_1_gram29_checked : box12271_1_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram29_run box12271_1_gram29_left_eq box12271_1_gram29_right_eq box12271_1_gram30_checked box12271_1_gram31_checked

private def box12271_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram28_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b591a4a18381b2b25151b021b0b230b130b120))).map Grid.toRows)
private def box12271_1_gram32_run0 : Option (Grid 12) := box12271_1_gram32_run0Rows.map Grid.ofRows
private theorem box12271_1_gram32_run0_eq : (box12271_1_gram28_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b591a4a18381b2b25151b021b0b230b130b120)) = box12271_1_gram32_run0 := by decide +kernel

private theorem box12271_1_gram32_run : box12271_1_gram28_right.bind (run row12271Orientation.signs 14 0x321021b932b892b682b591a4a18381b2b25151b021b0b230b130b120) = box12271_1_gram32_run0 :=
  box12271_1_gram32_run0_eq

def box12271_1_gram32 : Tree 12 := .close 14 0x321021b932b892b682b591a4a18381b2b25151b021b0b230b130b120
private theorem box12271_1_gram32_checked : box12271_1_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram32_run (by decide +kernel)

def box12271_1_gram28 : Tree 12 := .split 1 0xa3b7 0 11 (82863392438244) box12271_1_gram29 box12271_1_gram32
private theorem box12271_1_gram28_checked : box12271_1_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram28_run box12271_1_gram28_left_eq box12271_1_gram28_right_eq box12271_1_gram29_checked box12271_1_gram32_checked

def box12271_1_gram26 : Tree 12 := .split 3 0x512050b8b120 3 11 (-158096880126787) box12271_1_gram27 box12271_1_gram28
private theorem box12271_1_gram26_checked : box12271_1_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram26_run box12271_1_gram26_left_eq box12271_1_gram26_right_eq box12271_1_gram27_checked box12271_1_gram28_checked

def box12271_1_gram16 : Tree 12 := .split 0 0x0 0 11 (58530719935417) box12271_1_gram17 box12271_1_gram26
private theorem box12271_1_gram16_checked : box12271_1_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram16_run box12271_1_gram16_left_eq box12271_1_gram16_right_eq box12271_1_gram17_checked box12271_1_gram26_checked

private def box12271_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram15_right.bind (run row12271Orientation.signs 4 0x657363b863b787b3))).map Grid.toRows)
private def box12271_1_gram33_run0 : Option (Grid 12) := box12271_1_gram33_run0Rows.map Grid.ofRows
private theorem box12271_1_gram33_run0_eq : (box12271_1_gram15_right.bind (run row12271Orientation.signs 4 0x657363b863b787b3)) = box12271_1_gram33_run0 := by decide +kernel

private theorem box12271_1_gram33_run : box12271_1_gram15_right.bind (run row12271Orientation.signs 4 0x657363b863b787b3) = box12271_1_gram33_run0 :=
  box12271_1_gram33_run0_eq

private def box12271_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram33_run0 0 0 0 11 (58530719935417) false).map Grid.toRows)
private def box12271_1_gram33_left : Option (Grid 12) := box12271_1_gram33_leftRows.map Grid.ofRows
private theorem box12271_1_gram33_left_eq : splitChild? row12271Orientation.signs box12271_1_gram33_run0 0 0 0 11 (58530719935417) false = box12271_1_gram33_left := by decide +kernel

private def box12271_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram33_run0 0 0 0 11 (58530719935417) true).map Grid.toRows)
private def box12271_1_gram33_right : Option (Grid 12) := box12271_1_gram33_rightRows.map Grid.ofRows
private theorem box12271_1_gram33_right_eq : splitChild? row12271Orientation.signs box12271_1_gram33_run0 0 0 0 11 (58530719935417) true = box12271_1_gram33_right := by decide +kernel

private def box12271_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram33_left.bind (run row12271Orientation.signs 19 0xb860b630863060b3607363b063b8b386607386b063b0605265b363b886b0605270b850b850b2))).map Grid.toRows)
private def box12271_1_gram34_run0 : Option (Grid 12) := box12271_1_gram34_run0Rows.map Grid.ofRows
private theorem box12271_1_gram34_run0_eq : (box12271_1_gram33_left.bind (run row12271Orientation.signs 19 0xb860b630863060b3607363b063b8b386607386b063b0605265b363b886b0605270b850b850b2)) = box12271_1_gram34_run0 := by decide +kernel

private theorem box12271_1_gram34_run : box12271_1_gram33_left.bind (run row12271Orientation.signs 19 0xb860b630863060b3607363b063b8b386607386b063b0605265b363b886b0605270b850b850b2) = box12271_1_gram34_run0 :=
  box12271_1_gram34_run0_eq

def box12271_1_gram34 : Tree 12 := .close 19 0xb860b630863060b3607363b063b8b386607386b063b0605265b363b886b0605270b850b850b2
private theorem box12271_1_gram34_checked : box12271_1_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram34_run (by decide +kernel)

private def box12271_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram33_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_1_gram35_run0 : Option (Grid 12) := box12271_1_gram35_run0Rows.map Grid.ofRows
private theorem box12271_1_gram35_run0_eq : (box12271_1_gram33_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_1_gram35_run0 := by decide +kernel

private theorem box12271_1_gram35_run : box12271_1_gram33_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_1_gram35_run0 :=
  box12271_1_gram35_run0_eq

private def box12271_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram35_run0 0 0 3 11 (-85130682984262) false).map Grid.toRows)
private def box12271_1_gram35_left : Option (Grid 12) := box12271_1_gram35_leftRows.map Grid.ofRows
private theorem box12271_1_gram35_left_eq : splitChild? row12271Orientation.signs box12271_1_gram35_run0 0 0 3 11 (-85130682984262) false = box12271_1_gram35_left := by decide +kernel

private def box12271_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram35_run0 0 0 3 11 (-85130682984262) true).map Grid.toRows)
private def box12271_1_gram35_right : Option (Grid 12) := box12271_1_gram35_rightRows.map Grid.ofRows
private theorem box12271_1_gram35_right_eq : splitChild? row12271Orientation.signs box12271_1_gram35_run0 0 0 3 11 (-85130682984262) true = box12271_1_gram35_right := by decide +kernel

private def box12271_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram35_left.bind (run row12271Orientation.signs 19 0x312032b6b2536352321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3))).map Grid.toRows)
private def box12271_1_gram36_run0 : Option (Grid 12) := box12271_1_gram36_run0Rows.map Grid.ofRows
private theorem box12271_1_gram36_run0_eq : (box12271_1_gram35_left.bind (run row12271Orientation.signs 19 0x312032b6b2536352321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3)) = box12271_1_gram36_run0 := by decide +kernel

private theorem box12271_1_gram36_run : box12271_1_gram35_left.bind (run row12271Orientation.signs 19 0x312032b6b2536352321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3) = box12271_1_gram36_run0 :=
  box12271_1_gram36_run0_eq

def box12271_1_gram36 : Tree 12 := .close 19 0x312032b6b2536352321021303210326021306052326065a7a5b3605253b8a3b765a7a6b3a5b3
private theorem box12271_1_gram36_checked : box12271_1_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram36_run (by decide +kernel)

private def box12271_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram35_right.bind (run row12271Orientation.signs 19 0x3210219792b632b691a4a9839783a173b2637263b25393b863b853a893b763b7a37587b3a5b3))).map Grid.toRows)
private def box12271_1_gram37_run0 : Option (Grid 12) := box12271_1_gram37_run0Rows.map Grid.ofRows
private theorem box12271_1_gram37_run0_eq : (box12271_1_gram35_right.bind (run row12271Orientation.signs 19 0x3210219792b632b691a4a9839783a173b2637263b25393b863b853a893b763b7a37587b3a5b3)) = box12271_1_gram37_run0 := by decide +kernel

private theorem box12271_1_gram37_run : box12271_1_gram35_right.bind (run row12271Orientation.signs 19 0x3210219792b632b691a4a9839783a173b2637263b25393b863b853a893b763b7a37587b3a5b3) = box12271_1_gram37_run0 :=
  box12271_1_gram37_run0_eq

def box12271_1_gram37 : Tree 12 := .close 19 0x3210219792b632b691a4a9839783a173b2637263b25393b863b853a893b763b7a37587b3a5b3
private theorem box12271_1_gram37_checked : box12271_1_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram37_run (by decide +kernel)

def box12271_1_gram35 : Tree 12 := .split 1 0x50b8 3 11 (-85130682984262) box12271_1_gram36 box12271_1_gram37
private theorem box12271_1_gram35_checked : box12271_1_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram33_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram35_run box12271_1_gram35_left_eq box12271_1_gram35_right_eq box12271_1_gram36_checked box12271_1_gram37_checked

def box12271_1_gram33 : Tree 12 := .split 4 0x657363b863b787b3 0 11 (58530719935417) box12271_1_gram34 box12271_1_gram35
private theorem box12271_1_gram33_checked : box12271_1_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram33_run box12271_1_gram33_left_eq box12271_1_gram33_right_eq box12271_1_gram34_checked box12271_1_gram35_checked

def box12271_1_gram15 : Tree 12 := .split 0 0x0 3 11 (-124929373640301) box12271_1_gram16 box12271_1_gram33
private theorem box12271_1_gram15_checked : box12271_1_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box12271_1_gram15_run box12271_1_gram15_left_eq box12271_1_gram15_right_eq box12271_1_gram16_checked box12271_1_gram33_checked

private def box12271_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram14_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120))).map Grid.toRows)
private def box12271_1_gram38_run0 : Option (Grid 12) := box12271_1_gram38_run0Rows.map Grid.ofRows
private theorem box12271_1_gram38_run0_eq : (box12271_1_gram14_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120)) = box12271_1_gram38_run0 := by decide +kernel

private theorem box12271_1_gram38_run : box12271_1_gram14_right.bind (run row12271Orientation.signs 5 0x93b893b7b31090b8b120) = box12271_1_gram38_run0 :=
  box12271_1_gram38_run0_eq

private def box12271_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram38_run0 0 0 3 11 (-95884335280568) false).map Grid.toRows)
private def box12271_1_gram38_left : Option (Grid 12) := box12271_1_gram38_leftRows.map Grid.ofRows
private theorem box12271_1_gram38_left_eq : splitChild? row12271Orientation.signs box12271_1_gram38_run0 0 0 3 11 (-95884335280568) false = box12271_1_gram38_left := by decide +kernel

private def box12271_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_1_gram38_run0 0 0 3 11 (-95884335280568) true).map Grid.toRows)
private def box12271_1_gram38_right : Option (Grid 12) := box12271_1_gram38_rightRows.map Grid.ofRows
private theorem box12271_1_gram38_right_eq : splitChild? row12271Orientation.signs box12271_1_gram38_run0 0 0 3 11 (-95884335280568) true = box12271_1_gram38_right := by decide +kernel

private def box12271_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram38_left.bind (run row12271Orientation.signs 21 0x321021b932b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130))).map Grid.toRows)
private def box12271_1_gram39_run0 : Option (Grid 12) := box12271_1_gram39_run0Rows.map Grid.ofRows
private theorem box12271_1_gram39_run0_eq : (box12271_1_gram38_left.bind (run row12271Orientation.signs 21 0x321021b932b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130)) = box12271_1_gram39_run0 := by decide +kernel

private theorem box12271_1_gram39_run : box12271_1_gram38_left.bind (run row12271Orientation.signs 21 0x321021b932b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130) = box12271_1_gram39_run0 :=
  box12271_1_gram39_run0_eq

def box12271_1_gram39 : Tree 12 := .close 21 0x321021b932b882b5b28591a4a9b3a1838170b1302130b310b21032b8a3b782b587b370b3b083b230b130
private theorem box12271_1_gram39_checked : box12271_1_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_1_gram39_run (by decide +kernel)

private def box12271_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_1_gram38_right.bind (run row12271Orientation.signs 12 0x9071903191a4a983a183817070b997b893b8a37587b3a5b3))).map Grid.toRows)
private def box12271_1_gram40_run0 : Option (Grid 12) := box12271_1_gram40_run0Rows.map Grid.ofRows
private theorem box12271_1_gram40_run0_eq : (box12271_1_gram38_right.bind (run row12271Orientation.signs 12 0x9071903191a4a983a183817070b997b893b8a37587b3a5b3)) = box12271_1_gram40_run0 := by decide +kernel

private theorem box12271_1_gram40_run : box12271_1_gram38_right.bind (run row12271Orientation.signs 12 0x9071903191a4a983a183817070b997b893b8a37587b3a5b3) = box12271_1_gram40_run0 :=
  box12271_1_gram40_run0_eq

def box12271_1_gram40 : Tree 12 := .close 12 0x9071903191a4a983a183817070b997b893b8a37587b3a5b3
private theorem box12271_1_gram40_checked : box12271_1_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_1_gram40_run (by decide +kernel)

def box12271_1_gram38 : Tree 12 := .split 5 0x93b893b7b31090b8b120 3 11 (-95884335280568) box12271_1_gram39 box12271_1_gram40
private theorem box12271_1_gram38_checked : box12271_1_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram38_run box12271_1_gram38_left_eq box12271_1_gram38_right_eq box12271_1_gram39_checked box12271_1_gram40_checked

def box12271_1_gram14 : Tree 12 := .split 0 0x0 0 11 (107196064941071) box12271_1_gram15 box12271_1_gram38
private theorem box12271_1_gram14_checked : box12271_1_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_1_gram14_run box12271_1_gram14_left_eq box12271_1_gram14_right_eq box12271_1_gram15_checked box12271_1_gram38_checked

def box12271_1_gram0 : Tree 12 := .split 12 0xb2852130321082b5b2852130321082b5b28521303210b3a8 0 11 (9865374929763) box12271_1_gram1 box12271_1_gram14
private theorem box12271_1_gram0_checked : box12271_1_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_1_start = true :=
  Tree.checkToFrom_split_eq box12271_1_gram0_run box12271_1_gram0_left_eq box12271_1_gram0_right_eq box12271_1_gram1_checked box12271_1_gram14_checked

def box12271_1 : CoherenceTree 12 := .box box12271_1_gram0

theorem box12271_1_checked : box12271_1.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12271_1_gram0)
    box12271_1_start_eq box12271_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
