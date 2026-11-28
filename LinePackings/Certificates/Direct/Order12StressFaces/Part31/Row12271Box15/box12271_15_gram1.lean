module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box15.Bounds

/-! # Gram checks for row 12271 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram0_left.bind (run row12271Orientation.signs 1 0x50b2))).map Grid.toRows)
private def box12271_15_gram1_run0 : Option (Grid 12) := box12271_15_gram1_run0Rows.map Grid.ofRows
private theorem box12271_15_gram1_run0_eq : (box12271_15_gram0_left.bind (run row12271Orientation.signs 1 0x50b2)) = box12271_15_gram1_run0 := by decide +kernel

private theorem box12271_15_gram1_run : box12271_15_gram0_left.bind (run row12271Orientation.signs 1 0x50b2) = box12271_15_gram1_run0 :=
  box12271_15_gram1_run0_eq

private def box12271_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_run0 0 0 0 11 (-72756251254082) false).map Grid.toRows)
private def box12271_15_gram1_left : Option (Grid 12) := box12271_15_gram1_leftRows.map Grid.ofRows
private theorem box12271_15_gram1_left_eq : splitChild? row12271Orientation.signs box12271_15_gram1_run0 0 0 0 11 (-72756251254082) false = box12271_15_gram1_left := by decide +kernel

private def box12271_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_run0 0 0 0 11 (-72756251254082) true).map Grid.toRows)
private def box12271_15_gram1_right : Option (Grid 12) := box12271_15_gram1_rightRows.map Grid.ofRows
private theorem box12271_15_gram1_right_eq : splitChild? row12271Orientation.signs box12271_15_gram1_run0 0 0 0 11 (-72756251254082) true = box12271_15_gram1_right := by decide +kernel

private theorem box12271_15_gram2_run : box12271_15_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram1_left

private def box12271_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_left 0 0 3 11 (-140285688345030) false).map Grid.toRows)
private def box12271_15_gram2_left : Option (Grid 12) := box12271_15_gram2_leftRows.map Grid.ofRows
private theorem box12271_15_gram2_left_eq : splitChild? row12271Orientation.signs box12271_15_gram1_left 0 0 3 11 (-140285688345030) false = box12271_15_gram2_left := by decide +kernel

private def box12271_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_left 0 0 3 11 (-140285688345030) true).map Grid.toRows)
private def box12271_15_gram2_right : Option (Grid 12) := box12271_15_gram2_rightRows.map Grid.ofRows
private theorem box12271_15_gram2_right_eq : splitChild? row12271Orientation.signs box12271_15_gram1_left 0 0 3 11 (-140285688345030) true = box12271_15_gram2_right := by decide +kernel

private theorem box12271_15_gram3_run : box12271_15_gram2_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram2_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram2_left

private def box12271_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram2_left 0 0 0 11 (-119832102738002) false).map Grid.toRows)
private def box12271_15_gram3_left : Option (Grid 12) := box12271_15_gram3_leftRows.map Grid.ofRows
private theorem box12271_15_gram3_left_eq : splitChild? row12271Orientation.signs box12271_15_gram2_left 0 0 0 11 (-119832102738002) false = box12271_15_gram3_left := by decide +kernel

private def box12271_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram2_left 0 0 0 11 (-119832102738002) true).map Grid.toRows)
private def box12271_15_gram3_right : Option (Grid 12) := box12271_15_gram3_rightRows.map Grid.ofRows
private theorem box12271_15_gram3_right_eq : splitChild? row12271Orientation.signs box12271_15_gram2_left 0 0 0 11 (-119832102738002) true = box12271_15_gram3_right := by decide +kernel

private def box12271_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram3_left.bind (run row12271Orientation.signs 14 0xb07370b272b121b0b1302130b320b120b2103210b07370b221b0b130))).map Grid.toRows)
private def box12271_15_gram4_run0 : Option (Grid 12) := box12271_15_gram4_run0Rows.map Grid.ofRows
private theorem box12271_15_gram4_run0_eq : (box12271_15_gram3_left.bind (run row12271Orientation.signs 14 0xb07370b272b121b0b1302130b320b120b2103210b07370b221b0b130)) = box12271_15_gram4_run0 := by decide +kernel

private theorem box12271_15_gram4_run : box12271_15_gram3_left.bind (run row12271Orientation.signs 14 0xb07370b272b121b0b1302130b320b120b2103210b07370b221b0b130) = box12271_15_gram4_run0 :=
  box12271_15_gram4_run0_eq

def box12271_15_gram4 : Tree 12 := .close 14 0xb07370b272b121b0b1302130b320b120b2103210b07370b221b0b130
private theorem box12271_15_gram4_checked : box12271_15_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram4_run (by decide +kernel)

private theorem box12271_15_gram5_run : box12271_15_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram3_right

private def box12271_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram3_right 0 0 3 11 (-174992272997235) false).map Grid.toRows)
private def box12271_15_gram5_left : Option (Grid 12) := box12271_15_gram5_leftRows.map Grid.ofRows
private theorem box12271_15_gram5_left_eq : splitChild? row12271Orientation.signs box12271_15_gram3_right 0 0 3 11 (-174992272997235) false = box12271_15_gram5_left := by decide +kernel

private def box12271_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram3_right 0 0 3 11 (-174992272997235) true).map Grid.toRows)
private def box12271_15_gram5_right : Option (Grid 12) := box12271_15_gram5_rightRows.map Grid.ofRows
private theorem box12271_15_gram5_right_eq : splitChild? row12271Orientation.signs box12271_15_gram3_right 0 0 3 11 (-174992272997235) true = box12271_15_gram5_right := by decide +kernel

private def box12271_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram5_left.bind (run row12271Orientation.signs 29 0x312032b882b521b5b28582b0b250b130513082b580a3a07350b2b05251b0b250b130a08770b3b073507370b87083875350b2a04153b8a3b787b3))).map Grid.toRows)
private def box12271_15_gram6_run0 : Option (Grid 12) := box12271_15_gram6_run0Rows.map Grid.ofRows
private theorem box12271_15_gram6_run0_eq : (box12271_15_gram5_left.bind (run row12271Orientation.signs 29 0x312032b882b521b5b28582b0b250b130513082b580a3a07350b2b05251b0b250b130a08770b3b073507370b87083875350b2a04153b8a3b787b3)) = box12271_15_gram6_run0 := by decide +kernel

private theorem box12271_15_gram6_run : box12271_15_gram5_left.bind (run row12271Orientation.signs 29 0x312032b882b521b5b28582b0b250b130513082b580a3a07350b2b05251b0b250b130a08770b3b073507370b87083875350b2a04153b8a3b787b3) = box12271_15_gram6_run0 :=
  box12271_15_gram6_run0_eq

def box12271_15_gram6 : Tree 12 := .close 29 0x312032b882b521b5b28582b0b250b130513082b580a3a07350b2b05251b0b250b130a08770b3b073507370b87083875350b2a04153b8a3b787b3
private theorem box12271_15_gram6_checked : box12271_15_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram6_run (by decide +kernel)

private def box12271_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3))).map Grid.toRows)
private def box12271_15_gram7_run0 : Option (Grid 12) := box12271_15_gram7_run0Rows.map Grid.ofRows
private theorem box12271_15_gram7_run0_eq : (box12271_15_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3)) = box12271_15_gram7_run0 := by decide +kernel

private theorem box12271_15_gram7_run : box12271_15_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3) = box12271_15_gram7_run0 :=
  box12271_15_gram7_run0_eq

def box12271_15_gram7 : Tree 12 := .close 4 0xb07370b8708387b3
private theorem box12271_15_gram7_checked : box12271_15_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram7_run (by decide +kernel)

def box12271_15_gram5 : Tree 12 := .split 0 0x0 3 11 (-174992272997235) box12271_15_gram6 box12271_15_gram7
private theorem box12271_15_gram5_checked : box12271_15_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram5_run box12271_15_gram5_left_eq box12271_15_gram5_right_eq box12271_15_gram6_checked box12271_15_gram7_checked

def box12271_15_gram3 : Tree 12 := .split 0 0x0 0 11 (-119832102738002) box12271_15_gram4 box12271_15_gram5
private theorem box12271_15_gram3_checked : box12271_15_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram3_run box12271_15_gram3_left_eq box12271_15_gram3_right_eq box12271_15_gram4_checked box12271_15_gram5_checked

private def box12271_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram2_right.bind (run row12271Orientation.signs 11 0xb630b320321060b321b0b380b13063b863b7b083b173))).map Grid.toRows)
private def box12271_15_gram8_run0 : Option (Grid 12) := box12271_15_gram8_run0Rows.map Grid.ofRows
private theorem box12271_15_gram8_run0_eq : (box12271_15_gram2_right.bind (run row12271Orientation.signs 11 0xb630b320321060b321b0b380b13063b863b7b083b173)) = box12271_15_gram8_run0 := by decide +kernel

private theorem box12271_15_gram8_run : box12271_15_gram2_right.bind (run row12271Orientation.signs 11 0xb630b320321060b321b0b380b13063b863b7b083b173) = box12271_15_gram8_run0 :=
  box12271_15_gram8_run0_eq

def box12271_15_gram8 : Tree 12 := .close 11 0xb630b320321060b321b0b380b13063b863b7b083b173
private theorem box12271_15_gram8_checked : box12271_15_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram8_run (by decide +kernel)

def box12271_15_gram2 : Tree 12 := .split 0 0x0 3 11 (-140285688345030) box12271_15_gram3 box12271_15_gram8
private theorem box12271_15_gram2_checked : box12271_15_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram2_run box12271_15_gram2_left_eq box12271_15_gram2_right_eq box12271_15_gram3_checked box12271_15_gram8_checked

private theorem box12271_15_gram9_run : box12271_15_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram1_right

private def box12271_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_right 0 0 3 11 (-133844419259797) false).map Grid.toRows)
private def box12271_15_gram9_left : Option (Grid 12) := box12271_15_gram9_leftRows.map Grid.ofRows
private theorem box12271_15_gram9_left_eq : splitChild? row12271Orientation.signs box12271_15_gram1_right 0 0 3 11 (-133844419259797) false = box12271_15_gram9_left := by decide +kernel

private def box12271_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram1_right 0 0 3 11 (-133844419259797) true).map Grid.toRows)
private def box12271_15_gram9_right : Option (Grid 12) := box12271_15_gram9_rightRows.map Grid.ofRows
private theorem box12271_15_gram9_right_eq : splitChild? row12271Orientation.signs box12271_15_gram1_right 0 0 3 11 (-133844419259797) true = box12271_15_gram9_right := by decide +kernel

private theorem box12271_15_gram10_run : box12271_15_gram9_left.bind (run row12271Orientation.signs 0 0x0) = box12271_15_gram9_left :=
  run_from_zero row12271Orientation.signs 0 box12271_15_gram9_left

private def box12271_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram9_left 0 0 0 11 (-25680399770162) false).map Grid.toRows)
private def box12271_15_gram10_left : Option (Grid 12) := box12271_15_gram10_leftRows.map Grid.ofRows
private theorem box12271_15_gram10_left_eq : splitChild? row12271Orientation.signs box12271_15_gram9_left 0 0 0 11 (-25680399770162) false = box12271_15_gram10_left := by decide +kernel

private def box12271_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram9_left 0 0 0 11 (-25680399770162) true).map Grid.toRows)
private def box12271_15_gram10_right : Option (Grid 12) := box12271_15_gram10_rightRows.map Grid.ofRows
private theorem box12271_15_gram10_right_eq : splitChild? row12271Orientation.signs box12271_15_gram9_left 0 0 0 11 (-25680399770162) true = box12271_15_gram10_right := by decide +kernel

private def box12271_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2))).map Grid.toRows)
private def box12271_15_gram11_run0 : Option (Grid 12) := box12271_15_gram11_run0Rows.map Grid.ofRows
private theorem box12271_15_gram11_run0_eq : (box12271_15_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2)) = box12271_15_gram11_run0 := by decide +kernel

private theorem box12271_15_gram11_run : box12271_15_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2) = box12271_15_gram11_run0 :=
  box12271_15_gram11_run0_eq

private def box12271_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram11_run0 0 0 3 11 (-171771638454618) false).map Grid.toRows)
private def box12271_15_gram11_left : Option (Grid 12) := box12271_15_gram11_leftRows.map Grid.ofRows
private theorem box12271_15_gram11_left_eq : splitChild? row12271Orientation.signs box12271_15_gram11_run0 0 0 3 11 (-171771638454618) false = box12271_15_gram11_left := by decide +kernel

private def box12271_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram11_run0 0 0 3 11 (-171771638454618) true).map Grid.toRows)
private def box12271_15_gram11_right : Option (Grid 12) := box12271_15_gram11_rightRows.map Grid.ofRows
private theorem box12271_15_gram11_right_eq : splitChild? row12271Orientation.signs box12271_15_gram11_run0 0 0 3 11 (-171771638454618) true = box12271_15_gram11_right := by decide +kernel

private def box12271_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram11_left.bind (run row12271Orientation.signs 3 0x875353b8a3b7))).map Grid.toRows)
private def box12271_15_gram12_run0 : Option (Grid 12) := box12271_15_gram12_run0Rows.map Grid.ofRows
private theorem box12271_15_gram12_run0_eq : (box12271_15_gram11_left.bind (run row12271Orientation.signs 3 0x875353b8a3b7)) = box12271_15_gram12_run0 := by decide +kernel

private theorem box12271_15_gram12_run : box12271_15_gram11_left.bind (run row12271Orientation.signs 3 0x875353b8a3b7) = box12271_15_gram12_run0 :=
  box12271_15_gram12_run0_eq

private def box12271_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram12_run0 0 0 0 11 (-49218325512122) false).map Grid.toRows)
private def box12271_15_gram12_left : Option (Grid 12) := box12271_15_gram12_leftRows.map Grid.ofRows
private theorem box12271_15_gram12_left_eq : splitChild? row12271Orientation.signs box12271_15_gram12_run0 0 0 0 11 (-49218325512122) false = box12271_15_gram12_left := by decide +kernel

private def box12271_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram12_run0 0 0 0 11 (-49218325512122) true).map Grid.toRows)
private def box12271_15_gram12_right : Option (Grid 12) := box12271_15_gram12_rightRows.map Grid.ofRows
private theorem box12271_15_gram12_right_eq : splitChild? row12271Orientation.signs box12271_15_gram12_run0 0 0 0 11 (-49218325512122) true = box12271_15_gram12_right := by decide +kernel

private def box12271_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram12_left.bind (run row12271Orientation.signs 10 0x50b2b25050b2b25050b2b250507350b2a04170b8))).map Grid.toRows)
private def box12271_15_gram13_run0 : Option (Grid 12) := box12271_15_gram13_run0Rows.map Grid.ofRows
private theorem box12271_15_gram13_run0_eq : (box12271_15_gram12_left.bind (run row12271Orientation.signs 10 0x50b2b25050b2b25050b2b250507350b2a04170b8)) = box12271_15_gram13_run0 := by decide +kernel

private theorem box12271_15_gram13_run : box12271_15_gram12_left.bind (run row12271Orientation.signs 10 0x50b2b25050b2b25050b2b250507350b2a04170b8) = box12271_15_gram13_run0 :=
  box12271_15_gram13_run0_eq

private def box12271_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram13_run0 0 0 3 11 (-190735248052029) false).map Grid.toRows)
private def box12271_15_gram13_left : Option (Grid 12) := box12271_15_gram13_leftRows.map Grid.ofRows
private theorem box12271_15_gram13_left_eq : splitChild? row12271Orientation.signs box12271_15_gram13_run0 0 0 3 11 (-190735248052029) false = box12271_15_gram13_left := by decide +kernel

private def box12271_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram13_run0 0 0 3 11 (-190735248052029) true).map Grid.toRows)
private def box12271_15_gram13_right : Option (Grid 12) := box12271_15_gram13_rightRows.map Grid.ofRows
private theorem box12271_15_gram13_right_eq : splitChild? row12271Orientation.signs box12271_15_gram13_run0 0 0 3 11 (-190735248052029) true = box12271_15_gram13_right := by decide +kernel

private def box12271_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram13_left.bind (run row12271Orientation.signs 30 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b082b5b28582b0b25082b550b2b250507353b8a3b7a08787b370b350b2b250))).map Grid.toRows)
private def box12271_15_gram14_run0 : Option (Grid 12) := box12271_15_gram14_run0Rows.map Grid.ofRows
private theorem box12271_15_gram14_run0_eq : (box12271_15_gram13_left.bind (run row12271Orientation.signs 30 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b082b5b28582b0b25082b550b2b250507353b8a3b7a08787b370b350b2b250)) = box12271_15_gram14_run0 := by decide +kernel

private theorem box12271_15_gram14_run : box12271_15_gram13_left.bind (run row12271Orientation.signs 30 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b082b5b28582b0b25082b550b2b250507353b8a3b7a08787b370b350b2b250) = box12271_15_gram14_run0 :=
  box12271_15_gram14_run0_eq

def box12271_15_gram14 : Tree 12 := .close 30 0x20b882b5b28580a3a073705350b282b082b5b28580a3a073705350b282b082b5b28582b0b25082b550b2b250507353b8a3b7a08787b370b350b2b250
private theorem box12271_15_gram14_checked : box12271_15_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram14_run (by decide +kernel)

private def box12271_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram13_right.bind (run row12271Orientation.signs 20 0x5280825050b882b580a3a073705350b282b0b25053b850b8a3b7a08787b380b370b3b07350b2b250))).map Grid.toRows)
private def box12271_15_gram15_run0 : Option (Grid 12) := box12271_15_gram15_run0Rows.map Grid.ofRows
private theorem box12271_15_gram15_run0_eq : (box12271_15_gram13_right.bind (run row12271Orientation.signs 20 0x5280825050b882b580a3a073705350b282b0b25053b850b8a3b7a08787b380b370b3b07350b2b250)) = box12271_15_gram15_run0 := by decide +kernel

private theorem box12271_15_gram15_run : box12271_15_gram13_right.bind (run row12271Orientation.signs 20 0x5280825050b882b580a3a073705350b282b0b25053b850b8a3b7a08787b380b370b3b07350b2b250) = box12271_15_gram15_run0 :=
  box12271_15_gram15_run0_eq

def box12271_15_gram15 : Tree 12 := .close 20 0x5280825050b882b580a3a073705350b282b0b25053b850b8a3b7a08787b380b370b3b07350b2b250
private theorem box12271_15_gram15_checked : box12271_15_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram15_run (by decide +kernel)

def box12271_15_gram13 : Tree 12 := .split 10 0x50b2b25050b2b25050b2b250507350b2a04170b8 3 11 (-190735248052029) box12271_15_gram14 box12271_15_gram15
private theorem box12271_15_gram13_checked : box12271_15_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram13_run box12271_15_gram13_left_eq box12271_15_gram13_right_eq box12271_15_gram14_checked box12271_15_gram15_checked

private def box12271_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b280b260b2b1322130321032b892b682b5b285b18381b282b0213032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_15_gram16_run0 : Option (Grid 12) := box12271_15_gram16_run0Rows.map Grid.ofRows
private theorem box12271_15_gram16_run0_eq : (box12271_15_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b280b260b2b1322130321032b892b682b5b285b18381b282b0213032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130)) = box12271_15_gram16_run0 := by decide +kernel

private def box12271_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram16_run0.bind (run row12271Orientation.signs 30 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b2))).map Grid.toRows)
private def box12271_15_gram16_run32 : Option (Grid 12) := box12271_15_gram16_run32Rows.map Grid.ofRows
private theorem box12271_15_gram16_run32_eq : (box12271_15_gram16_run0.bind (run row12271Orientation.signs 30 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b2)) = box12271_15_gram16_run32 := by decide +kernel

private theorem box12271_15_gram16_run : box12271_15_gram12_right.bind (run row12271Orientation.signs 62 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b280b260b2b1322130321032b892b682b5b285b18381b282b0213032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130) = box12271_15_gram16_run32 :=
  run_from_eq row12271Orientation.signs 32 30 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b280b260b2b1322130321032b892b682b5b285b18381b282b0213032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130 box12271_15_gram16_run0_eq (box12271_15_gram16_run32_eq)

def box12271_15_gram16 : Tree 12 := .close 62 0x321021b932b892b6b19682b5b28591b292b182b061b0b9802130321061b9b1a4b183a18391b290b260b290b1b18081306130b285b18391b281b290b280b260b2b1322130321032b892b682b5b285b18381b282b0213032b882b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130
private theorem box12271_15_gram16_checked : box12271_15_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram16_run (by decide +kernel)

def box12271_15_gram12 : Tree 12 := .split 3 0x875353b8a3b7 0 11 (-49218325512122) box12271_15_gram13 box12271_15_gram16
private theorem box12271_15_gram12_checked : box12271_15_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram12_run box12271_15_gram12_left_eq box12271_15_gram12_right_eq box12271_15_gram13_checked box12271_15_gram16_checked

private def box12271_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram11_right.bind (run row12271Orientation.signs 15 0x82b5b25050b2b250b0738073507370b3875353b870b8a3b793b787b3b183))).map Grid.toRows)
private def box12271_15_gram17_run0 : Option (Grid 12) := box12271_15_gram17_run0Rows.map Grid.ofRows
private theorem box12271_15_gram17_run0_eq : (box12271_15_gram11_right.bind (run row12271Orientation.signs 15 0x82b5b25050b2b250b0738073507370b3875353b870b8a3b793b787b3b183)) = box12271_15_gram17_run0 := by decide +kernel

private theorem box12271_15_gram17_run : box12271_15_gram11_right.bind (run row12271Orientation.signs 15 0x82b5b25050b2b250b0738073507370b3875353b870b8a3b793b787b3b183) = box12271_15_gram17_run0 :=
  box12271_15_gram17_run0_eq

private def box12271_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram17_run0 0 0 0 11 (-45131404621569) false).map Grid.toRows)
private def box12271_15_gram17_left : Option (Grid 12) := box12271_15_gram17_leftRows.map Grid.ofRows
private theorem box12271_15_gram17_left_eq : splitChild? row12271Orientation.signs box12271_15_gram17_run0 0 0 0 11 (-45131404621569) false = box12271_15_gram17_left := by decide +kernel

private def box12271_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram17_run0 0 0 0 11 (-45131404621569) true).map Grid.toRows)
private def box12271_15_gram17_right : Option (Grid 12) := box12271_15_gram17_rightRows.map Grid.ofRows
private theorem box12271_15_gram17_right_eq : splitChild? row12271Orientation.signs box12271_15_gram17_run0 0 0 0 11 (-45131404621569) true = box12271_15_gram17_right := by decide +kernel

private def box12271_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram17_left.bind (run row12271Orientation.signs 10 0x312032b882b5b28582b0b25050b221b0b250b130))).map Grid.toRows)
private def box12271_15_gram18_run0 : Option (Grid 12) := box12271_15_gram18_run0Rows.map Grid.ofRows
private theorem box12271_15_gram18_run0_eq : (box12271_15_gram17_left.bind (run row12271Orientation.signs 10 0x312032b882b5b28582b0b25050b221b0b250b130)) = box12271_15_gram18_run0 := by decide +kernel

private theorem box12271_15_gram18_run : box12271_15_gram17_left.bind (run row12271Orientation.signs 10 0x312032b882b5b28582b0b25050b221b0b250b130) = box12271_15_gram18_run0 :=
  box12271_15_gram18_run0_eq

def box12271_15_gram18 : Tree 12 := .close 10 0x312032b882b5b28582b0b25050b221b0b250b130
private theorem box12271_15_gram18_checked : box12271_15_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram18_run (by decide +kernel)

private def box12271_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram17_right.bind (run row12271Orientation.signs 27 0x61b7b1a7a194a98393b291b261b26152513292b132b051b0b28071302130321032b8a1b792b682b5b285705350b282b021b0b250b130))).map Grid.toRows)
private def box12271_15_gram19_run0 : Option (Grid 12) := box12271_15_gram19_run0Rows.map Grid.ofRows
private theorem box12271_15_gram19_run0_eq : (box12271_15_gram17_right.bind (run row12271Orientation.signs 27 0x61b7b1a7a194a98393b291b261b26152513292b132b051b0b28071302130321032b8a1b792b682b5b285705350b282b021b0b250b130)) = box12271_15_gram19_run0 := by decide +kernel

private theorem box12271_15_gram19_run : box12271_15_gram17_right.bind (run row12271Orientation.signs 27 0x61b7b1a7a194a98393b291b261b26152513292b132b051b0b28071302130321032b8a1b792b682b5b285705350b282b021b0b250b130) = box12271_15_gram19_run0 :=
  box12271_15_gram19_run0_eq

def box12271_15_gram19 : Tree 12 := .close 27 0x61b7b1a7a194a98393b291b261b26152513292b132b051b0b28071302130321032b8a1b792b682b5b285705350b282b021b0b250b130
private theorem box12271_15_gram19_checked : box12271_15_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram19_run (by decide +kernel)

def box12271_15_gram17 : Tree 12 := .split 15 0x82b5b25050b2b250b0738073507370b3875353b870b8a3b793b787b3b183 0 11 (-45131404621569) box12271_15_gram18 box12271_15_gram19
private theorem box12271_15_gram17_checked : box12271_15_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram17_run box12271_15_gram17_left_eq box12271_15_gram17_right_eq box12271_15_gram18_checked box12271_15_gram19_checked

def box12271_15_gram11 : Tree 12 := .split 2 0x50b850b2 3 11 (-171771638454618) box12271_15_gram12 box12271_15_gram17
private theorem box12271_15_gram11_checked : box12271_15_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram11_run box12271_15_gram11_left_eq box12271_15_gram11_right_eq box12271_15_gram12_checked box12271_15_gram17_checked

private def box12271_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram10_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_15_gram20_run0 : Option (Grid 12) := box12271_15_gram20_run0Rows.map Grid.ofRows
private theorem box12271_15_gram20_run0_eq : (box12271_15_gram10_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_15_gram20_run0 := by decide +kernel

private theorem box12271_15_gram20_run : box12271_15_gram10_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_15_gram20_run0 :=
  box12271_15_gram20_run0_eq

private def box12271_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram20_run0 0 0 3 11 (-171771638454618) false).map Grid.toRows)
private def box12271_15_gram20_left : Option (Grid 12) := box12271_15_gram20_leftRows.map Grid.ofRows
private theorem box12271_15_gram20_left_eq : splitChild? row12271Orientation.signs box12271_15_gram20_run0 0 0 3 11 (-171771638454618) false = box12271_15_gram20_left := by decide +kernel

private def box12271_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram20_run0 0 0 3 11 (-171771638454618) true).map Grid.toRows)
private def box12271_15_gram20_right : Option (Grid 12) := box12271_15_gram20_rightRows.map Grid.ofRows
private theorem box12271_15_gram20_right_eq : splitChild? row12271Orientation.signs box12271_15_gram20_run0 0 0 3 11 (-171771638454618) true = box12271_15_gram20_right := by decide +kernel

private def box12271_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram20_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3))).map Grid.toRows)
private def box12271_15_gram21_run0 : Option (Grid 12) := box12271_15_gram21_run0Rows.map Grid.ofRows
private theorem box12271_15_gram21_run0_eq : (box12271_15_gram20_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3)) = box12271_15_gram21_run0 := by decide +kernel

private theorem box12271_15_gram21_run : box12271_15_gram20_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3) = box12271_15_gram21_run0 :=
  box12271_15_gram21_run0_eq

private def box12271_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram21_run0 0 0 0 11 (-2142474028202) false).map Grid.toRows)
private def box12271_15_gram21_left : Option (Grid 12) := box12271_15_gram21_leftRows.map Grid.ofRows
private theorem box12271_15_gram21_left_eq : splitChild? row12271Orientation.signs box12271_15_gram21_run0 0 0 0 11 (-2142474028202) false = box12271_15_gram21_left := by decide +kernel

private def box12271_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram21_run0 0 0 0 11 (-2142474028202) true).map Grid.toRows)
private def box12271_15_gram21_right : Option (Grid 12) := box12271_15_gram21_rightRows.map Grid.ofRows
private theorem box12271_15_gram21_right_eq : splitChild? row12271Orientation.signs box12271_15_gram21_run0 0 0 0 11 (-2142474028202) true = box12271_15_gram21_right := by decide +kernel

private def box12271_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram21_left.bind (run row12271Orientation.signs 32 0x90b290b191b290b292b121b0b12092b6b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_15_gram22_run0 : Option (Grid 12) := box12271_15_gram22_run0Rows.map Grid.ofRows
private theorem box12271_15_gram22_run0_eq : (box12271_15_gram21_left.bind (run row12271Orientation.signs 32 0x90b290b191b290b292b121b0b12092b6b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130)) = box12271_15_gram22_run0 := by decide +kernel

private def box12271_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram22_run0.bind (run row12271Orientation.signs 8 0x90b290b191b290b292b121b0b12092b6))).map Grid.toRows)
private def box12271_15_gram22_run32 : Option (Grid 12) := box12271_15_gram22_run32Rows.map Grid.ofRows
private theorem box12271_15_gram22_run32_eq : (box12271_15_gram22_run0.bind (run row12271Orientation.signs 8 0x90b290b191b290b292b121b0b12092b6)) = box12271_15_gram22_run32 := by decide +kernel

private theorem box12271_15_gram22_run : box12271_15_gram21_left.bind (run row12271Orientation.signs 40 0x90b290b191b290b292b121b0b12092b6b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130) = box12271_15_gram22_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0x90b290b191b290b292b121b0b12092b6b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130 box12271_15_gram22_run0_eq (box12271_15_gram22_run32_eq)

private def box12271_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram22_run32 0 0 3 11 (-190735248052029) false).map Grid.toRows)
private def box12271_15_gram22_left : Option (Grid 12) := box12271_15_gram22_leftRows.map Grid.ofRows
private theorem box12271_15_gram22_left_eq : splitChild? row12271Orientation.signs box12271_15_gram22_run32 0 0 3 11 (-190735248052029) false = box12271_15_gram22_left := by decide +kernel

private def box12271_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram22_run32 0 0 3 11 (-190735248052029) true).map Grid.toRows)
private def box12271_15_gram22_right : Option (Grid 12) := box12271_15_gram22_rightRows.map Grid.ofRows
private theorem box12271_15_gram22_right_eq : splitChild? row12271Orientation.signs box12271_15_gram22_run32 0 0 3 11 (-190735248052029) true = box12271_15_gram22_right := by decide +kernel

private def box12271_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram22_left.bind (run row12271Orientation.signs 20 0x10b990b6b1a491a4a18391b281b290b1b490b980a980a3b792b690b6a0b360b290b14031b980b130))).map Grid.toRows)
private def box12271_15_gram23_run0 : Option (Grid 12) := box12271_15_gram23_run0Rows.map Grid.ofRows
private theorem box12271_15_gram23_run0_eq : (box12271_15_gram22_left.bind (run row12271Orientation.signs 20 0x10b990b6b1a491a4a18391b281b290b1b490b980a980a3b792b690b6a0b360b290b14031b980b130)) = box12271_15_gram23_run0 := by decide +kernel

private theorem box12271_15_gram23_run : box12271_15_gram22_left.bind (run row12271Orientation.signs 20 0x10b990b6b1a491a4a18391b281b290b1b490b980a980a3b792b690b6a0b360b290b14031b980b130) = box12271_15_gram23_run0 :=
  box12271_15_gram23_run0_eq

def box12271_15_gram23 : Tree 12 := .close 20 0x10b990b6b1a491a4a18391b281b290b1b490b980a980a3b792b690b6a0b360b290b14031b980b130
private theorem box12271_15_gram23_checked : box12271_15_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram23_run (by decide +kernel)

private def box12271_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram22_right.bind (run row12271Orientation.signs 32 0xa194a183a9b281b2a941a24192b091b0b9802130321042b9a8b74296a285a5b3b183a183a573875381b290b290b1a2b092b02130321064b953b832b8a3b792b687b3b18381b2b980))).map Grid.toRows)
private def box12271_15_gram24_run0 : Option (Grid 12) := box12271_15_gram24_run0Rows.map Grid.ofRows
private theorem box12271_15_gram24_run0_eq : (box12271_15_gram22_right.bind (run row12271Orientation.signs 32 0xa194a183a9b281b2a941a24192b091b0b9802130321042b9a8b74296a285a5b3b183a183a573875381b290b290b1a2b092b02130321064b953b832b8a3b792b687b3b18381b2b980)) = box12271_15_gram24_run0 := by decide +kernel

private def box12271_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram24_run0.bind (run row12271Orientation.signs 4 0xa194a183a9b281b2))).map Grid.toRows)
private def box12271_15_gram24_run32 : Option (Grid 12) := box12271_15_gram24_run32Rows.map Grid.ofRows
private theorem box12271_15_gram24_run32_eq : (box12271_15_gram24_run0.bind (run row12271Orientation.signs 4 0xa194a183a9b281b2)) = box12271_15_gram24_run32 := by decide +kernel

private theorem box12271_15_gram24_run : box12271_15_gram22_right.bind (run row12271Orientation.signs 36 0xa194a183a9b281b2a941a24192b091b0b9802130321042b9a8b74296a285a5b3b183a183a573875381b290b290b1a2b092b02130321064b953b832b8a3b792b687b3b18381b2b980) = box12271_15_gram24_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0xa194a183a9b281b2a941a24192b091b0b9802130321042b9a8b74296a285a5b3b183a183a573875381b290b290b1a2b092b02130321064b953b832b8a3b792b687b3b18381b2b980 box12271_15_gram24_run0_eq (box12271_15_gram24_run32_eq)

def box12271_15_gram24 : Tree 12 := .close 36 0xa194a183a9b281b2a941a24192b091b0b9802130321042b9a8b74296a285a5b3b183a183a573875381b290b290b1a2b092b02130321064b953b832b8a3b792b687b3b18381b2b980
private theorem box12271_15_gram24_checked : box12271_15_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram24_run (by decide +kernel)

def box12271_15_gram22 : Tree 12 := .split 40 0x90b290b191b290b292b121b0b12092b6b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b082b5b28582b0b25050b882b550b2b250b130 3 11 (-190735248052029) box12271_15_gram23 box12271_15_gram24
private theorem box12271_15_gram22_checked : box12271_15_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram22_run box12271_15_gram22_left_eq box12271_15_gram22_right_eq box12271_15_gram23_checked box12271_15_gram24_checked

private def box12271_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram21_right.bind (run row12271Orientation.signs 6 0x82b5b250512090b850b8b130))).map Grid.toRows)
private def box12271_15_gram25_run0 : Option (Grid 12) := box12271_15_gram25_run0Rows.map Grid.ofRows
private theorem box12271_15_gram25_run0_eq : (box12271_15_gram21_right.bind (run row12271Orientation.signs 6 0x82b5b250512090b850b8b130)) = box12271_15_gram25_run0 := by decide +kernel

private theorem box12271_15_gram25_run : box12271_15_gram21_right.bind (run row12271Orientation.signs 6 0x82b5b250512090b850b8b130) = box12271_15_gram25_run0 :=
  box12271_15_gram25_run0_eq

private def box12271_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram25_run0 0 0 3 11 (-190735248052029) false).map Grid.toRows)
private def box12271_15_gram25_left : Option (Grid 12) := box12271_15_gram25_leftRows.map Grid.ofRows
private theorem box12271_15_gram25_left_eq : splitChild? row12271Orientation.signs box12271_15_gram25_run0 0 0 3 11 (-190735248052029) false = box12271_15_gram25_left := by decide +kernel

private def box12271_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram25_run0 0 0 3 11 (-190735248052029) true).map Grid.toRows)
private def box12271_15_gram25_right : Option (Grid 12) := box12271_15_gram25_rightRows.map Grid.ofRows
private theorem box12271_15_gram25_right_eq : splitChild? row12271Orientation.signs box12271_15_gram25_run0 0 0 3 11 (-190735248052029) true = box12271_15_gram25_right := by decide +kernel

private def box12271_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram25_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_15_gram26_run0 : Option (Grid 12) := box12271_15_gram26_run0Rows.map Grid.ofRows
private theorem box12271_15_gram26_run0_eq : (box12271_15_gram25_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_15_gram26_run0 := by decide +kernel

private theorem box12271_15_gram26_run : box12271_15_gram25_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_15_gram26_run0 :=
  box12271_15_gram26_run0_eq

def box12271_15_gram26 : Tree 12 := .close 1 0xb130
private theorem box12271_15_gram26_checked : box12271_15_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram26_run (by decide +kernel)

private def box12271_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram25_right.bind (run row12271Orientation.signs 15 0xb1a4a183a083a57381b0a8b7a5b3a0b3b183875381b053b8a3b787b3b183))).map Grid.toRows)
private def box12271_15_gram27_run0 : Option (Grid 12) := box12271_15_gram27_run0Rows.map Grid.ofRows
private theorem box12271_15_gram27_run0_eq : (box12271_15_gram25_right.bind (run row12271Orientation.signs 15 0xb1a4a183a083a57381b0a8b7a5b3a0b3b183875381b053b8a3b787b3b183)) = box12271_15_gram27_run0 := by decide +kernel

private theorem box12271_15_gram27_run : box12271_15_gram25_right.bind (run row12271Orientation.signs 15 0xb1a4a183a083a57381b0a8b7a5b3a0b3b183875381b053b8a3b787b3b183) = box12271_15_gram27_run0 :=
  box12271_15_gram27_run0_eq

private def box12271_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram27_run0 0 0 0 11 (9626488842778) false).map Grid.toRows)
private def box12271_15_gram27_left : Option (Grid 12) := box12271_15_gram27_leftRows.map Grid.ofRows
private theorem box12271_15_gram27_left_eq : splitChild? row12271Orientation.signs box12271_15_gram27_run0 0 0 0 11 (9626488842778) false = box12271_15_gram27_left := by decide +kernel

private def box12271_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram27_run0 0 0 0 11 (9626488842778) true).map Grid.toRows)
private def box12271_15_gram27_right : Option (Grid 12) := box12271_15_gram27_rightRows.map Grid.ofRows
private theorem box12271_15_gram27_right_eq : splitChild? row12271Orientation.signs box12271_15_gram27_run0 0 0 0 11 (9626488842778) true = box12271_15_gram27_right := by decide +kernel

private def box12271_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram27_left.bind (run row12271Orientation.signs 32 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b690b64296b285a25360b292b190b164b0a2b082b042b091b021b0b4a04210321032b892b682b5b28590b260b292b140a182b021b082b5b285a1b482b0b250b130))).map Grid.toRows)
private def box12271_15_gram28_run0 : Option (Grid 12) := box12271_15_gram28_run0Rows.map Grid.ofRows
private theorem box12271_15_gram28_run0_eq : (box12271_15_gram27_left.bind (run row12271Orientation.signs 32 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b690b64296b285a25360b292b190b164b0a2b082b042b091b021b0b4a04210321032b892b682b5b28590b260b292b140a182b021b082b5b285a1b482b0b250b130)) = box12271_15_gram28_run0 := by decide +kernel

private def box12271_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram28_run0.bind (run row12271Orientation.signs 12 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b6))).map Grid.toRows)
private def box12271_15_gram28_run32 : Option (Grid 12) := box12271_15_gram28_run32Rows.map Grid.ofRows
private theorem box12271_15_gram28_run32_eq : (box12271_15_gram28_run0.bind (run row12271Orientation.signs 12 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b6)) = box12271_15_gram28_run32 := by decide +kernel

private theorem box12271_15_gram28_run : box12271_15_gram27_left.bind (run row12271Orientation.signs 44 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b690b64296b285a25360b292b190b164b0a2b082b042b091b021b0b4a04210321032b892b682b5b28590b260b292b140a182b021b082b5b285a1b482b0b250b130) = box12271_15_gram28_run32 :=
  run_from_eq row12271Orientation.signs 32 12 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b690b64296b285a25360b292b190b164b0a2b082b042b091b021b0b4a04210321032b892b682b5b28590b260b292b140a182b021b082b5b285a1b482b0b250b130 box12271_15_gram28_run0_eq (box12271_15_gram28_run32_eq)

def box12271_15_gram28 : Tree 12 := .close 44 0xb094b4a390b2b4a242a1a2414031432143b0b980321092b690b64296b285a25360b292b190b164b0a2b082b042b091b021b0b4a04210321032b892b682b5b28590b260b292b140a182b021b082b5b285a1b482b0b250b130
private theorem box12271_15_gram28_checked : box12271_15_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram28_run (by decide +kernel)

private def box12271_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram27_right.bind (run row12271Orientation.signs 13 0xa194a941a9b091b090b191b090b660b2b25151b021b0b250b130))).map Grid.toRows)
private def box12271_15_gram29_run0 : Option (Grid 12) := box12271_15_gram29_run0Rows.map Grid.ofRows
private theorem box12271_15_gram29_run0_eq : (box12271_15_gram27_right.bind (run row12271Orientation.signs 13 0xa194a941a9b091b090b191b090b660b2b25151b021b0b250b130)) = box12271_15_gram29_run0 := by decide +kernel

private theorem box12271_15_gram29_run : box12271_15_gram27_right.bind (run row12271Orientation.signs 13 0xa194a941a9b091b090b191b090b660b2b25151b021b0b250b130) = box12271_15_gram29_run0 :=
  box12271_15_gram29_run0_eq

def box12271_15_gram29 : Tree 12 := .close 13 0xa194a941a9b091b090b191b090b660b2b25151b021b0b250b130
private theorem box12271_15_gram29_checked : box12271_15_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram29_run (by decide +kernel)

def box12271_15_gram27 : Tree 12 := .split 15 0xb1a4a183a083a57381b0a8b7a5b3a0b3b183875381b053b8a3b787b3b183 0 11 (9626488842778) box12271_15_gram28 box12271_15_gram29
private theorem box12271_15_gram27_checked : box12271_15_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram27_run box12271_15_gram27_left_eq box12271_15_gram27_right_eq box12271_15_gram28_checked box12271_15_gram29_checked

def box12271_15_gram25 : Tree 12 := .split 6 0x82b5b250512090b850b8b130 3 11 (-190735248052029) box12271_15_gram26 box12271_15_gram27
private theorem box12271_15_gram25_checked : box12271_15_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram25_run box12271_15_gram25_left_eq box12271_15_gram25_right_eq box12271_15_gram26_checked box12271_15_gram27_checked

def box12271_15_gram21 : Tree 12 := .split 5 0xa0838173a3b787b3a0b3 0 11 (-2142474028202) box12271_15_gram22 box12271_15_gram25
private theorem box12271_15_gram21_checked : box12271_15_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram21_run box12271_15_gram21_left_eq box12271_15_gram21_right_eq box12271_15_gram22_checked box12271_15_gram25_checked

private def box12271_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram20_right.bind (run row12271Orientation.signs 7 0xb1838173875353b8a3b763b787b3))).map Grid.toRows)
private def box12271_15_gram30_run0 : Option (Grid 12) := box12271_15_gram30_run0Rows.map Grid.ofRows
private theorem box12271_15_gram30_run0_eq : (box12271_15_gram20_right.bind (run row12271Orientation.signs 7 0xb1838173875353b8a3b763b787b3)) = box12271_15_gram30_run0 := by decide +kernel

private theorem box12271_15_gram30_run : box12271_15_gram20_right.bind (run row12271Orientation.signs 7 0xb1838173875353b8a3b763b787b3) = box12271_15_gram30_run0 :=
  box12271_15_gram30_run0_eq

private def box12271_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram30_run0 0 0 0 11 (-2142474028202) false).map Grid.toRows)
private def box12271_15_gram30_left : Option (Grid 12) := box12271_15_gram30_leftRows.map Grid.ofRows
private theorem box12271_15_gram30_left_eq : splitChild? row12271Orientation.signs box12271_15_gram30_run0 0 0 0 11 (-2142474028202) false = box12271_15_gram30_left := by decide +kernel

private def box12271_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram30_run0 0 0 0 11 (-2142474028202) true).map Grid.toRows)
private def box12271_15_gram30_right : Option (Grid 12) := box12271_15_gram30_rightRows.map Grid.ofRows
private theorem box12271_15_gram30_right_eq : splitChild? row12271Orientation.signs box12271_15_gram30_run0 0 0 0 11 (-2142474028202) true = box12271_15_gram30_right := by decide +kernel

private def box12271_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram30_left.bind (run row12271Orientation.signs 32 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b02130632032b893b792b682b5b28560b282b032b06120321082b5b28560b282b082b5b285807382b082b5b28570b382b051b021b0b25070b850b861b782b550b2b250b130))).map Grid.toRows)
private def box12271_15_gram31_run0 : Option (Grid 12) := box12271_15_gram31_run0Rows.map Grid.ofRows
private theorem box12271_15_gram31_run0_eq : (box12271_15_gram30_left.bind (run row12271Orientation.signs 32 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b02130632032b893b792b682b5b28560b282b032b06120321082b5b28560b282b082b5b285807382b082b5b28570b382b051b021b0b25070b850b861b782b550b2b250b130)) = box12271_15_gram31_run0 := by decide +kernel

private def box12271_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram31_run0.bind (run row12271Orientation.signs 20 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b021306320))).map Grid.toRows)
private def box12271_15_gram31_run32 : Option (Grid 12) := box12271_15_gram31_run32Rows.map Grid.ofRows
private theorem box12271_15_gram31_run32_eq : (box12271_15_gram31_run0.bind (run row12271Orientation.signs 20 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b021306320)) = box12271_15_gram31_run32 := by decide +kernel

private theorem box12271_15_gram31_run : box12271_15_gram30_left.bind (run row12271Orientation.signs 52 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b02130632032b893b792b682b5b28560b282b032b06120321082b5b28560b282b082b5b285807382b082b5b28570b382b051b021b0b25070b850b861b782b550b2b250b130) = box12271_15_gram31_run32 :=
  run_from_eq row12271Orientation.signs 32 20 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b02130632032b893b792b682b5b28560b282b032b06120321082b5b28560b282b082b5b285807382b082b5b28570b382b051b021b0b25070b850b861b782b550b2b250b130 box12271_15_gram31_run0_eq (box12271_15_gram31_run32_eq)

def box12271_15_gram31 : Tree 12 := .close 52 0xb1a771b6b196b17691a4a194a983a1838163815393b263b291b261b2b132513286b032b02130632032b893b792b682b5b28560b282b032b06120321082b5b28560b282b082b5b285807382b082b5b28570b382b051b021b0b25070b850b861b782b550b2b250b130
private theorem box12271_15_gram31_checked : box12271_15_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram31_run (by decide +kernel)

private def box12271_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram30_right.bind (run row12271Orientation.signs 4 0x90b850b882b5b250))).map Grid.toRows)
private def box12271_15_gram32_run0 : Option (Grid 12) := box12271_15_gram32_run0Rows.map Grid.ofRows
private theorem box12271_15_gram32_run0_eq : (box12271_15_gram30_right.bind (run row12271Orientation.signs 4 0x90b850b882b5b250)) = box12271_15_gram32_run0 := by decide +kernel

private theorem box12271_15_gram32_run : box12271_15_gram30_right.bind (run row12271Orientation.signs 4 0x90b850b882b5b250) = box12271_15_gram32_run0 :=
  box12271_15_gram32_run0_eq

private def box12271_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram32_run0 0 0 3 11 (-152808028857208) false).map Grid.toRows)
private def box12271_15_gram32_left : Option (Grid 12) := box12271_15_gram32_leftRows.map Grid.ofRows
private theorem box12271_15_gram32_left_eq : splitChild? row12271Orientation.signs box12271_15_gram32_run0 0 0 3 11 (-152808028857208) false = box12271_15_gram32_left := by decide +kernel

private def box12271_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram32_run0 0 0 3 11 (-152808028857208) true).map Grid.toRows)
private def box12271_15_gram32_right : Option (Grid 12) := box12271_15_gram32_rightRows.map Grid.ofRows
private theorem box12271_15_gram32_right_eq : splitChild? row12271Orientation.signs box12271_15_gram32_run0 0 0 3 11 (-152808028857208) true = box12271_15_gram32_right := by decide +kernel

private def box12271_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram32_left.bind (run row12271Orientation.signs 8 0xb183a083817375b8a8b7a3b787b3a0b3))).map Grid.toRows)
private def box12271_15_gram33_run0 : Option (Grid 12) := box12271_15_gram33_run0Rows.map Grid.ofRows
private theorem box12271_15_gram33_run0_eq : (box12271_15_gram32_left.bind (run row12271Orientation.signs 8 0xb183a083817375b8a8b7a3b787b3a0b3)) = box12271_15_gram33_run0 := by decide +kernel

private theorem box12271_15_gram33_run : box12271_15_gram32_left.bind (run row12271Orientation.signs 8 0xb183a083817375b8a8b7a3b787b3a0b3) = box12271_15_gram33_run0 :=
  box12271_15_gram33_run0_eq

private def box12271_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram33_run0 0 0 0 11 (9626488842778) false).map Grid.toRows)
private def box12271_15_gram33_left : Option (Grid 12) := box12271_15_gram33_leftRows.map Grid.ofRows
private theorem box12271_15_gram33_left_eq : splitChild? row12271Orientation.signs box12271_15_gram33_run0 0 0 0 11 (9626488842778) false = box12271_15_gram33_left := by decide +kernel

private def box12271_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram33_run0 0 0 0 11 (9626488842778) true).map Grid.toRows)
private def box12271_15_gram33_right : Option (Grid 12) := box12271_15_gram33_rightRows.map Grid.ofRows
private theorem box12271_15_gram33_right_eq : splitChild? row12271Orientation.signs box12271_15_gram33_run0 0 0 0 11 (9626488842778) true = box12271_15_gram33_right := by decide +kernel

private def box12271_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram33_left.bind (run row12271Orientation.signs 32 0xa194a18391b292b1a941a9b091b081b021b0b25092b690b6b285a183a0738073507360b250b260b182b0612061b782b5b28570b370b182b081b021b0b250b130))).map Grid.toRows)
private def box12271_15_gram34_run0 : Option (Grid 12) := box12271_15_gram34_run0Rows.map Grid.ofRows
private theorem box12271_15_gram34_run0_eq : (box12271_15_gram33_left.bind (run row12271Orientation.signs 32 0xa194a18391b292b1a941a9b091b081b021b0b25092b690b6b285a183a0738073507360b250b260b182b0612061b782b5b28570b370b182b081b021b0b250b130)) = box12271_15_gram34_run0 := by decide +kernel

private theorem box12271_15_gram34_run : box12271_15_gram33_left.bind (run row12271Orientation.signs 32 0xa194a18391b292b1a941a9b091b081b021b0b25092b690b6b285a183a0738073507360b250b260b182b0612061b782b5b28570b370b182b081b021b0b250b130) = box12271_15_gram34_run0 :=
  box12271_15_gram34_run0_eq

def box12271_15_gram34 : Tree 12 := .close 32 0xa194a18391b292b1a941a9b091b081b021b0b25092b690b6b285a183a0738073507360b250b260b182b0612061b782b5b28570b370b182b081b021b0b250b130
private theorem box12271_15_gram34_checked : box12271_15_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram34_run (by decide +kernel)

private def box12271_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram33_right.bind (run row12271Orientation.signs 32 0xa194a941a9b091b0b98090b660b290b191b090b6b285b1a491a4a18390b260b292b182b081b021b082b5b285b1a491a4a18382b081b082b5b285b1a4a0b3a18382b081b0b250b130))).map Grid.toRows)
private def box12271_15_gram35_run0 : Option (Grid 12) := box12271_15_gram35_run0Rows.map Grid.ofRows
private theorem box12271_15_gram35_run0_eq : (box12271_15_gram33_right.bind (run row12271Orientation.signs 32 0xa194a941a9b091b0b98090b660b290b191b090b6b285b1a491a4a18390b260b292b182b081b021b082b5b285b1a491a4a18382b081b082b5b285b1a4a0b3a18382b081b0b250b130)) = box12271_15_gram35_run0 := by decide +kernel

private def box12271_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram35_run0.bind (run row12271Orientation.signs 4 0xa194a941a9b091b0))).map Grid.toRows)
private def box12271_15_gram35_run32 : Option (Grid 12) := box12271_15_gram35_run32Rows.map Grid.ofRows
private theorem box12271_15_gram35_run32_eq : (box12271_15_gram35_run0.bind (run row12271Orientation.signs 4 0xa194a941a9b091b0)) = box12271_15_gram35_run32 := by decide +kernel

private theorem box12271_15_gram35_run : box12271_15_gram33_right.bind (run row12271Orientation.signs 36 0xa194a941a9b091b0b98090b660b290b191b090b6b285b1a491a4a18390b260b292b182b081b021b082b5b285b1a491a4a18382b081b082b5b285b1a4a0b3a18382b081b0b250b130) = box12271_15_gram35_run32 :=
  run_from_eq row12271Orientation.signs 32 4 0xa194a941a9b091b0b98090b660b290b191b090b6b285b1a491a4a18390b260b292b182b081b021b082b5b285b1a491a4a18382b081b082b5b285b1a4a0b3a18382b081b0b250b130 box12271_15_gram35_run0_eq (box12271_15_gram35_run32_eq)

def box12271_15_gram35 : Tree 12 := .close 36 0xa194a941a9b091b0b98090b660b290b191b090b6b285b1a491a4a18390b260b292b182b081b021b082b5b285b1a491a4a18382b081b082b5b285b1a4a0b3a18382b081b0b250b130
private theorem box12271_15_gram35_checked : box12271_15_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram35_run (by decide +kernel)

def box12271_15_gram33 : Tree 12 := .split 8 0xb183a083817375b8a8b7a3b787b3a0b3 0 11 (9626488842778) box12271_15_gram34 box12271_15_gram35
private theorem box12271_15_gram33_checked : box12271_15_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram33_run box12271_15_gram33_left_eq box12271_15_gram33_right_eq box12271_15_gram34_checked box12271_15_gram35_checked

private def box12271_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram32_right.bind (run row12271Orientation.signs 32 0x321021b992b632b6b28591a482b0a980a13090b682b5a0b3a07380736073b253605232b021b03210b285a8b365b370b3875382b021b0b250b13063b853b870b850b8a3b763b780b3b183))).map Grid.toRows)
private def box12271_15_gram36_run0 : Option (Grid 12) := box12271_15_gram36_run0Rows.map Grid.ofRows
private theorem box12271_15_gram36_run0_eq : (box12271_15_gram32_right.bind (run row12271Orientation.signs 32 0x321021b992b632b6b28591a482b0a980a13090b682b5a0b3a07380736073b253605232b021b03210b285a8b365b370b3875382b021b0b250b13063b853b870b850b8a3b763b780b3b183)) = box12271_15_gram36_run0 := by decide +kernel

private def box12271_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram36_run0.bind (run row12271Orientation.signs 5 0x321021b992b632b6b285))).map Grid.toRows)
private def box12271_15_gram36_run32 : Option (Grid 12) := box12271_15_gram36_run32Rows.map Grid.ofRows
private theorem box12271_15_gram36_run32_eq : (box12271_15_gram36_run0.bind (run row12271Orientation.signs 5 0x321021b992b632b6b285)) = box12271_15_gram36_run32 := by decide +kernel

private theorem box12271_15_gram36_run : box12271_15_gram32_right.bind (run row12271Orientation.signs 37 0x321021b992b632b6b28591a482b0a980a13090b682b5a0b3a07380736073b253605232b021b03210b285a8b365b370b3875382b021b0b250b13063b853b870b850b8a3b763b780b3b183) = box12271_15_gram36_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0x321021b992b632b6b28591a482b0a980a13090b682b5a0b3a07380736073b253605232b021b03210b285a8b365b370b3875382b021b0b250b13063b853b870b850b8a3b763b780b3b183 box12271_15_gram36_run0_eq (box12271_15_gram36_run32_eq)

def box12271_15_gram36 : Tree 12 := .close 37 0x321021b992b632b6b28591a482b0a980a13090b682b5a0b3a07380736073b253605232b021b03210b285a8b365b370b3875382b021b0b250b13063b853b870b850b8a3b763b780b3b183
private theorem box12271_15_gram36_checked : box12271_15_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram36_run (by decide +kernel)

def box12271_15_gram32 : Tree 12 := .split 4 0x90b850b882b5b250 3 11 (-152808028857208) box12271_15_gram33 box12271_15_gram36
private theorem box12271_15_gram32_checked : box12271_15_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram32_run box12271_15_gram32_left_eq box12271_15_gram32_right_eq box12271_15_gram33_checked box12271_15_gram36_checked

def box12271_15_gram30 : Tree 12 := .split 7 0xb1838173875353b8a3b763b787b3 0 11 (-2142474028202) box12271_15_gram31 box12271_15_gram32
private theorem box12271_15_gram30_checked : box12271_15_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram30_run box12271_15_gram30_left_eq box12271_15_gram30_right_eq box12271_15_gram31_checked box12271_15_gram32_checked

def box12271_15_gram20 : Tree 12 := .split 1 0x50b8 3 11 (-171771638454618) box12271_15_gram21 box12271_15_gram30
private theorem box12271_15_gram20_checked : box12271_15_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram20_run box12271_15_gram20_left_eq box12271_15_gram20_right_eq box12271_15_gram21_checked box12271_15_gram30_checked

def box12271_15_gram10 : Tree 12 := .split 0 0x0 0 11 (-25680399770162) box12271_15_gram11 box12271_15_gram20
private theorem box12271_15_gram10_checked : box12271_15_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram10_run box12271_15_gram10_left_eq box12271_15_gram10_right_eq box12271_15_gram11_checked box12271_15_gram20_checked

private def box12271_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram9_right.bind (run row12271Orientation.signs 3 0xb38663b863b7))).map Grid.toRows)
private def box12271_15_gram37_run0 : Option (Grid 12) := box12271_15_gram37_run0Rows.map Grid.ofRows
private theorem box12271_15_gram37_run0_eq : (box12271_15_gram9_right.bind (run row12271Orientation.signs 3 0xb38663b863b7)) = box12271_15_gram37_run0 := by decide +kernel

private theorem box12271_15_gram37_run : box12271_15_gram9_right.bind (run row12271Orientation.signs 3 0xb38663b863b7) = box12271_15_gram37_run0 :=
  box12271_15_gram37_run0_eq

private def box12271_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram37_run0 0 0 0 11 (-25680399770162) false).map Grid.toRows)
private def box12271_15_gram37_left : Option (Grid 12) := box12271_15_gram37_leftRows.map Grid.ofRows
private theorem box12271_15_gram37_left_eq : splitChild? row12271Orientation.signs box12271_15_gram37_run0 0 0 0 11 (-25680399770162) false = box12271_15_gram37_left := by decide +kernel

private def box12271_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram37_run0 0 0 0 11 (-25680399770162) true).map Grid.toRows)
private def box12271_15_gram37_right : Option (Grid 12) := box12271_15_gram37_rightRows.map Grid.ofRows
private theorem box12271_15_gram37_right_eq : splitChild? row12271Orientation.signs box12271_15_gram37_run0 0 0 0 11 (-25680399770162) true = box12271_15_gram37_right := by decide +kernel

private def box12271_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram37_left.bind (run row12271Orientation.signs 6 0x605265b360b363b050b860b3))).map Grid.toRows)
private def box12271_15_gram38_run0 : Option (Grid 12) := box12271_15_gram38_run0Rows.map Grid.ofRows
private theorem box12271_15_gram38_run0_eq : (box12271_15_gram37_left.bind (run row12271Orientation.signs 6 0x605265b360b363b050b860b3)) = box12271_15_gram38_run0 := by decide +kernel

private theorem box12271_15_gram38_run : box12271_15_gram37_left.bind (run row12271Orientation.signs 6 0x605265b360b363b050b860b3) = box12271_15_gram38_run0 :=
  box12271_15_gram38_run0_eq

def box12271_15_gram38 : Tree 12 := .close 6 0x605265b360b363b050b860b3
private theorem box12271_15_gram38_checked : box12271_15_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram38_run (by decide +kernel)

private def box12271_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram37_right.bind (run row12271Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box12271_15_gram39_run0 : Option (Grid 12) := box12271_15_gram39_run0Rows.map Grid.ofRows
private theorem box12271_15_gram39_run0_eq : (box12271_15_gram37_right.bind (run row12271Orientation.signs 1 0x50b8)) = box12271_15_gram39_run0 := by decide +kernel

private theorem box12271_15_gram39_run : box12271_15_gram37_right.bind (run row12271Orientation.signs 1 0x50b8) = box12271_15_gram39_run0 :=
  box12271_15_gram39_run0_eq

private def box12271_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram39_run0 0 0 3 11 (-101566476930783) false).map Grid.toRows)
private def box12271_15_gram39_left : Option (Grid 12) := box12271_15_gram39_leftRows.map Grid.ofRows
private theorem box12271_15_gram39_left_eq : splitChild? row12271Orientation.signs box12271_15_gram39_run0 0 0 3 11 (-101566476930783) false = box12271_15_gram39_left := by decide +kernel

private def box12271_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_15_gram39_run0 0 0 3 11 (-101566476930783) true).map Grid.toRows)
private def box12271_15_gram39_right : Option (Grid 12) := box12271_15_gram39_rightRows.map Grid.ofRows
private theorem box12271_15_gram39_right_eq : splitChild? row12271Orientation.signs box12271_15_gram39_run0 0 0 3 11 (-101566476930783) true = box12271_15_gram39_right := by decide +kernel

private def box12271_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram39_left.bind (run row12271Orientation.signs 9 0xb63060b36073605270b865a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_15_gram40_run0 : Option (Grid 12) := box12271_15_gram40_run0Rows.map Grid.ofRows
private theorem box12271_15_gram40_run0_eq : (box12271_15_gram39_left.bind (run row12271Orientation.signs 9 0xb63060b36073605270b865a787b3a6b3a5b3)) = box12271_15_gram40_run0 := by decide +kernel

private theorem box12271_15_gram40_run : box12271_15_gram39_left.bind (run row12271Orientation.signs 9 0xb63060b36073605270b865a787b3a6b3a5b3) = box12271_15_gram40_run0 :=
  box12271_15_gram40_run0_eq

def box12271_15_gram40 : Tree 12 := .close 9 0xb63060b36073605270b865a787b3a6b3a5b3
private theorem box12271_15_gram40_checked : box12271_15_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box12271_15_gram40_run (by decide +kernel)

private def box12271_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_15_gram39_right.bind (run row12271Orientation.signs 2 0x807687b3))).map Grid.toRows)
private def box12271_15_gram41_run0 : Option (Grid 12) := box12271_15_gram41_run0Rows.map Grid.ofRows
private theorem box12271_15_gram41_run0_eq : (box12271_15_gram39_right.bind (run row12271Orientation.signs 2 0x807687b3)) = box12271_15_gram41_run0 := by decide +kernel

private theorem box12271_15_gram41_run : box12271_15_gram39_right.bind (run row12271Orientation.signs 2 0x807687b3) = box12271_15_gram41_run0 :=
  box12271_15_gram41_run0_eq

def box12271_15_gram41 : Tree 12 := .close 2 0x807687b3
private theorem box12271_15_gram41_checked : box12271_15_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box12271_15_gram41_run (by decide +kernel)

def box12271_15_gram39 : Tree 12 := .split 1 0x50b8 3 11 (-101566476930783) box12271_15_gram40 box12271_15_gram41
private theorem box12271_15_gram39_checked : box12271_15_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram39_run box12271_15_gram39_left_eq box12271_15_gram39_right_eq box12271_15_gram40_checked box12271_15_gram41_checked

def box12271_15_gram37 : Tree 12 := .split 3 0xb38663b863b7 0 11 (-25680399770162) box12271_15_gram38 box12271_15_gram39
private theorem box12271_15_gram37_checked : box12271_15_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram37_run box12271_15_gram37_left_eq box12271_15_gram37_right_eq box12271_15_gram38_checked box12271_15_gram39_checked

def box12271_15_gram9 : Tree 12 := .split 0 0x0 3 11 (-133844419259797) box12271_15_gram10 box12271_15_gram37
private theorem box12271_15_gram9_checked : box12271_15_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_15_gram9_run box12271_15_gram9_left_eq box12271_15_gram9_right_eq box12271_15_gram10_checked box12271_15_gram37_checked

def box12271_15_gram1 : Tree 12 := .split 1 0x50b2 0 11 (-72756251254082) box12271_15_gram2 box12271_15_gram9
theorem box12271_15_gram1_checked : box12271_15_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_15_gram1_run box12271_15_gram1_left_eq box12271_15_gram1_right_eq box12271_15_gram2_checked box12271_15_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
