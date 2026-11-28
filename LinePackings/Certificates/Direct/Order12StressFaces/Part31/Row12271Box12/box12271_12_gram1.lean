module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box12.Bounds

/-! # Gram checks for row 12271 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12271_12_gram1_run : box12271_12_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram0_left

private def box12271_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram0_left 0 0 0 11 (-76014084008742) false).map Grid.toRows)
private def box12271_12_gram1_left : Option (Grid 12) := box12271_12_gram1_leftRows.map Grid.ofRows
private theorem box12271_12_gram1_left_eq : splitChild? row12271Orientation.signs box12271_12_gram0_left 0 0 0 11 (-76014084008742) false = box12271_12_gram1_left := by decide +kernel

private def box12271_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram0_left 0 0 0 11 (-76014084008742) true).map Grid.toRows)
private def box12271_12_gram1_right : Option (Grid 12) := box12271_12_gram1_rightRows.map Grid.ofRows
private theorem box12271_12_gram1_right_eq : splitChild? row12271Orientation.signs box12271_12_gram0_left 0 0 0 11 (-76014084008742) true = box12271_12_gram1_right := by decide +kernel

private theorem box12271_12_gram2_run : box12271_12_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram1_left

private def box12271_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram1_left 0 0 3 11 (-140731121887656) false).map Grid.toRows)
private def box12271_12_gram2_left : Option (Grid 12) := box12271_12_gram2_leftRows.map Grid.ofRows
private theorem box12271_12_gram2_left_eq : splitChild? row12271Orientation.signs box12271_12_gram1_left 0 0 3 11 (-140731121887656) false = box12271_12_gram2_left := by decide +kernel

private def box12271_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram1_left 0 0 3 11 (-140731121887656) true).map Grid.toRows)
private def box12271_12_gram2_right : Option (Grid 12) := box12271_12_gram2_rightRows.map Grid.ofRows
private theorem box12271_12_gram2_right_eq : splitChild? row12271Orientation.signs box12271_12_gram1_left 0 0 3 11 (-140731121887656) true = box12271_12_gram2_right := by decide +kernel

private theorem box12271_12_gram3_run : box12271_12_gram2_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram2_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram2_left

private def box12271_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram2_left 0 0 0 11 (-123448189664972) false).map Grid.toRows)
private def box12271_12_gram3_left : Option (Grid 12) := box12271_12_gram3_leftRows.map Grid.ofRows
private theorem box12271_12_gram3_left_eq : splitChild? row12271Orientation.signs box12271_12_gram2_left 0 0 0 11 (-123448189664972) false = box12271_12_gram3_left := by decide +kernel

private def box12271_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram2_left 0 0 0 11 (-123448189664972) true).map Grid.toRows)
private def box12271_12_gram3_right : Option (Grid 12) := box12271_12_gram3_rightRows.map Grid.ofRows
private theorem box12271_12_gram3_right_eq : splitChild? row12271Orientation.signs box12271_12_gram2_left 0 0 0 11 (-123448189664972) true = box12271_12_gram3_right := by decide +kernel

private def box12271_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram3_left.bind (run row12271Orientation.signs 11 0xb07370b272b1b1302130b2103210b07370b221b0b130))).map Grid.toRows)
private def box12271_12_gram4_run0 : Option (Grid 12) := box12271_12_gram4_run0Rows.map Grid.ofRows
private theorem box12271_12_gram4_run0_eq : (box12271_12_gram3_left.bind (run row12271Orientation.signs 11 0xb07370b272b1b1302130b2103210b07370b221b0b130)) = box12271_12_gram4_run0 := by decide +kernel

private theorem box12271_12_gram4_run : box12271_12_gram3_left.bind (run row12271Orientation.signs 11 0xb07370b272b1b1302130b2103210b07370b221b0b130) = box12271_12_gram4_run0 :=
  box12271_12_gram4_run0_eq

def box12271_12_gram4 : Tree 12 := .close 11 0xb07370b272b1b1302130b2103210b07370b221b0b130
private theorem box12271_12_gram4_checked : box12271_12_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram4_run (by decide +kernel)

private theorem box12271_12_gram5_run : box12271_12_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram3_right

private def box12271_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram3_right 0 0 3 11 (-174660835908148) false).map Grid.toRows)
private def box12271_12_gram5_left : Option (Grid 12) := box12271_12_gram5_leftRows.map Grid.ofRows
private theorem box12271_12_gram5_left_eq : splitChild? row12271Orientation.signs box12271_12_gram3_right 0 0 3 11 (-174660835908148) false = box12271_12_gram5_left := by decide +kernel

private def box12271_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram3_right 0 0 3 11 (-174660835908148) true).map Grid.toRows)
private def box12271_12_gram5_right : Option (Grid 12) := box12271_12_gram5_rightRows.map Grid.ofRows
private theorem box12271_12_gram5_right_eq : splitChild? row12271Orientation.signs box12271_12_gram3_right 0 0 3 11 (-174660835908148) true = box12271_12_gram5_right := by decide +kernel

private def box12271_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram5_left.bind (run row12271Orientation.signs 24 0x813080b580a3a073705350b2b05281b0b250b130a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130))).map Grid.toRows)
private def box12271_12_gram6_run0 : Option (Grid 12) := box12271_12_gram6_run0Rows.map Grid.ofRows
private theorem box12271_12_gram6_run0_eq : (box12271_12_gram5_left.bind (run row12271Orientation.signs 24 0x813080b580a3a073705350b2b05281b0b250b130a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130)) = box12271_12_gram6_run0 := by decide +kernel

private theorem box12271_12_gram6_run : box12271_12_gram5_left.bind (run row12271Orientation.signs 24 0x813080b580a3a073705350b2b05281b0b250b130a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130) = box12271_12_gram6_run0 :=
  box12271_12_gram6_run0_eq

def box12271_12_gram6 : Tree 12 := .close 24 0x813080b580a3a073705350b2b05281b0b250b130a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130
private theorem box12271_12_gram6_checked : box12271_12_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram6_run (by decide +kernel)

private def box12271_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3))).map Grid.toRows)
private def box12271_12_gram7_run0 : Option (Grid 12) := box12271_12_gram7_run0Rows.map Grid.ofRows
private theorem box12271_12_gram7_run0_eq : (box12271_12_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3)) = box12271_12_gram7_run0 := by decide +kernel

private theorem box12271_12_gram7_run : box12271_12_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3) = box12271_12_gram7_run0 :=
  box12271_12_gram7_run0_eq

def box12271_12_gram7 : Tree 12 := .close 4 0xb07370b8708387b3
private theorem box12271_12_gram7_checked : box12271_12_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram7_run (by decide +kernel)

def box12271_12_gram5 : Tree 12 := .split 0 0x0 3 11 (-174660835908148) box12271_12_gram6 box12271_12_gram7
private theorem box12271_12_gram5_checked : box12271_12_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram5_run box12271_12_gram5_left_eq box12271_12_gram5_right_eq box12271_12_gram6_checked box12271_12_gram7_checked

def box12271_12_gram3 : Tree 12 := .split 0 0x0 0 11 (-123448189664972) box12271_12_gram4 box12271_12_gram5
private theorem box12271_12_gram3_checked : box12271_12_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram3_run box12271_12_gram3_left_eq box12271_12_gram3_right_eq box12271_12_gram4_checked box12271_12_gram5_checked

private def box12271_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram2_right.bind (run row12271Orientation.signs 13 0xb06363b0b360b63060b3b320321021b0b13063b863b7b083b173))).map Grid.toRows)
private def box12271_12_gram8_run0 : Option (Grid 12) := box12271_12_gram8_run0Rows.map Grid.ofRows
private theorem box12271_12_gram8_run0_eq : (box12271_12_gram2_right.bind (run row12271Orientation.signs 13 0xb06363b0b360b63060b3b320321021b0b13063b863b7b083b173)) = box12271_12_gram8_run0 := by decide +kernel

private theorem box12271_12_gram8_run : box12271_12_gram2_right.bind (run row12271Orientation.signs 13 0xb06363b0b360b63060b3b320321021b0b13063b863b7b083b173) = box12271_12_gram8_run0 :=
  box12271_12_gram8_run0_eq

def box12271_12_gram8 : Tree 12 := .close 13 0xb06363b0b360b63060b3b320321021b0b13063b863b7b083b173
private theorem box12271_12_gram8_checked : box12271_12_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram8_run (by decide +kernel)

def box12271_12_gram2 : Tree 12 := .split 0 0x0 3 11 (-140731121887656) box12271_12_gram3 box12271_12_gram8
private theorem box12271_12_gram2_checked : box12271_12_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram2_run box12271_12_gram2_left_eq box12271_12_gram2_right_eq box12271_12_gram3_checked box12271_12_gram8_checked

private theorem box12271_12_gram9_run : box12271_12_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram1_right

private def box12271_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram1_right 0 0 3 11 (-131919912123289) false).map Grid.toRows)
private def box12271_12_gram9_left : Option (Grid 12) := box12271_12_gram9_leftRows.map Grid.ofRows
private theorem box12271_12_gram9_left_eq : splitChild? row12271Orientation.signs box12271_12_gram1_right 0 0 3 11 (-131919912123289) false = box12271_12_gram9_left := by decide +kernel

private def box12271_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram1_right 0 0 3 11 (-131919912123289) true).map Grid.toRows)
private def box12271_12_gram9_right : Option (Grid 12) := box12271_12_gram9_rightRows.map Grid.ofRows
private theorem box12271_12_gram9_right_eq : splitChild? row12271Orientation.signs box12271_12_gram1_right 0 0 3 11 (-131919912123289) true = box12271_12_gram9_right := by decide +kernel

private theorem box12271_12_gram10_run : box12271_12_gram9_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram9_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram9_left

private def box12271_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram9_left 0 0 0 11 (-28579978352512) false).map Grid.toRows)
private def box12271_12_gram10_left : Option (Grid 12) := box12271_12_gram10_leftRows.map Grid.ofRows
private theorem box12271_12_gram10_left_eq : splitChild? row12271Orientation.signs box12271_12_gram9_left 0 0 0 11 (-28579978352512) false = box12271_12_gram10_left := by decide +kernel

private def box12271_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram9_left 0 0 0 11 (-28579978352512) true).map Grid.toRows)
private def box12271_12_gram10_right : Option (Grid 12) := box12271_12_gram10_rightRows.map Grid.ofRows
private theorem box12271_12_gram10_right_eq : splitChild? row12271Orientation.signs box12271_12_gram9_left 0 0 0 11 (-28579978352512) true = box12271_12_gram10_right := by decide +kernel

private theorem box12271_12_gram11_run : box12271_12_gram10_left.bind (run row12271Orientation.signs 0 0x0) = box12271_12_gram10_left :=
  run_from_zero row12271Orientation.signs 0 box12271_12_gram10_left

private def box12271_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram10_left 0 0 3 11 (-170255231025965) false).map Grid.toRows)
private def box12271_12_gram11_left : Option (Grid 12) := box12271_12_gram11_leftRows.map Grid.ofRows
private theorem box12271_12_gram11_left_eq : splitChild? row12271Orientation.signs box12271_12_gram10_left 0 0 3 11 (-170255231025965) false = box12271_12_gram11_left := by decide +kernel

private def box12271_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram10_left 0 0 3 11 (-170255231025965) true).map Grid.toRows)
private def box12271_12_gram11_right : Option (Grid 12) := box12271_12_gram11_rightRows.map Grid.ofRows
private theorem box12271_12_gram11_right_eq : splitChild? row12271Orientation.signs box12271_12_gram10_left 0 0 3 11 (-170255231025965) true = box12271_12_gram11_right := by decide +kernel

private def box12271_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram11_left.bind (run row12271Orientation.signs 8 0xa04170b8b1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_12_gram12_run0 : Option (Grid 12) := box12271_12_gram12_run0Rows.map Grid.ofRows
private theorem box12271_12_gram12_run0_eq : (box12271_12_gram11_left.bind (run row12271Orientation.signs 8 0xa04170b8b1838173875353b8a3b787b3)) = box12271_12_gram12_run0 := by decide +kernel

private theorem box12271_12_gram12_run : box12271_12_gram11_left.bind (run row12271Orientation.signs 8 0xa04170b8b1838173875353b8a3b787b3) = box12271_12_gram12_run0 :=
  box12271_12_gram12_run0_eq

private def box12271_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram12_run0 0 0 0 11 (-52297031180627) false).map Grid.toRows)
private def box12271_12_gram12_left : Option (Grid 12) := box12271_12_gram12_leftRows.map Grid.ofRows
private theorem box12271_12_gram12_left_eq : splitChild? row12271Orientation.signs box12271_12_gram12_run0 0 0 0 11 (-52297031180627) false = box12271_12_gram12_left := by decide +kernel

private def box12271_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram12_run0 0 0 0 11 (-52297031180627) true).map Grid.toRows)
private def box12271_12_gram12_right : Option (Grid 12) := box12271_12_gram12_rightRows.map Grid.ofRows
private theorem box12271_12_gram12_right_eq : splitChild? row12271Orientation.signs box12271_12_gram12_run0 0 0 0 11 (-52297031180627) true = box12271_12_gram12_right := by decide +kernel

private def box12271_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram12_left.bind (run row12271Orientation.signs 29 0x20b882b5b28580a3a073705350b2805282b082b5b28580a3a073705382b0b25050b2b25050b2b25082b550b2b250a08770b3507350b270b1b130))).map Grid.toRows)
private def box12271_12_gram13_run0 : Option (Grid 12) := box12271_12_gram13_run0Rows.map Grid.ofRows
private theorem box12271_12_gram13_run0_eq : (box12271_12_gram12_left.bind (run row12271Orientation.signs 29 0x20b882b5b28580a3a073705350b2805282b082b5b28580a3a073705382b0b25050b2b25050b2b25082b550b2b250a08770b3507350b270b1b130)) = box12271_12_gram13_run0 := by decide +kernel

private theorem box12271_12_gram13_run : box12271_12_gram12_left.bind (run row12271Orientation.signs 29 0x20b882b5b28580a3a073705350b2805282b082b5b28580a3a073705382b0b25050b2b25050b2b25082b550b2b250a08770b3507350b270b1b130) = box12271_12_gram13_run0 :=
  box12271_12_gram13_run0_eq

def box12271_12_gram13 : Tree 12 := .close 29 0x20b882b5b28580a3a073705350b2805282b082b5b28580a3a073705382b0b25050b2b25050b2b25082b550b2b250a08770b3507350b270b1b130
private theorem box12271_12_gram13_checked : box12271_12_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram13_run (by decide +kernel)

private def box12271_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b2b982b13292b182b02130321032b892b682b5b285b18381b282b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b130))).map Grid.toRows)
private def box12271_12_gram14_run0 : Option (Grid 12) := box12271_12_gram14_run0Rows.map Grid.ofRows
private theorem box12271_12_gram14_run0_eq : (box12271_12_gram12_right.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b285b1a4a18391b281b2b982b13292b182b02130321032b892b682b5b285b18381b282b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b130)) = box12271_12_gram14_run0 := by decide +kernel

private def box12271_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram14_run0.bind (run row12271Orientation.signs 6 0x321021b932b892b682b5b285))).map Grid.toRows)
private def box12271_12_gram14_run32 : Option (Grid 12) := box12271_12_gram14_run32Rows.map Grid.ofRows
private theorem box12271_12_gram14_run32_eq : (box12271_12_gram14_run0.bind (run row12271Orientation.signs 6 0x321021b932b892b682b5b285)) = box12271_12_gram14_run32 := by decide +kernel

private theorem box12271_12_gram14_run : box12271_12_gram12_right.bind (run row12271Orientation.signs 38 0x321021b932b892b682b5b285b1a4a18391b281b2b982b13292b182b02130321032b892b682b5b285b18381b282b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b130) = box12271_12_gram14_run32 :=
  run_from_eq row12271Orientation.signs 32 6 0x321021b932b892b682b5b285b1a4a18391b281b2b982b13292b182b02130321032b892b682b5b285b18381b282b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b130 box12271_12_gram14_run0_eq (box12271_12_gram14_run32_eq)

def box12271_12_gram14 : Tree 12 := .close 38 0x321021b932b892b682b5b285b1a4a18391b281b2b982b13292b182b02130321032b892b682b5b285b18381b282b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b130
private theorem box12271_12_gram14_checked : box12271_12_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram14_run (by decide +kernel)

def box12271_12_gram12 : Tree 12 := .split 8 0xa04170b8b1838173875353b8a3b787b3 0 11 (-52297031180627) box12271_12_gram13 box12271_12_gram14
private theorem box12271_12_gram12_checked : box12271_12_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram12_run box12271_12_gram12_left_eq box12271_12_gram12_right_eq box12271_12_gram13_checked box12271_12_gram14_checked

private def box12271_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram11_right.bind (run row12271Orientation.signs 26 0xb280b230321032b882b5b28582b0b2502130321082b5807350b2b05221b0b250b13070b3b0735073875350b253b870b887b3b183))).map Grid.toRows)
private def box12271_12_gram15_run0 : Option (Grid 12) := box12271_12_gram15_run0Rows.map Grid.ofRows
private theorem box12271_12_gram15_run0_eq : (box12271_12_gram11_right.bind (run row12271Orientation.signs 26 0xb280b230321032b882b5b28582b0b2502130321082b5807350b2b05221b0b250b13070b3b0735073875350b253b870b887b3b183)) = box12271_12_gram15_run0 := by decide +kernel

private theorem box12271_12_gram15_run : box12271_12_gram11_right.bind (run row12271Orientation.signs 26 0xb280b230321032b882b5b28582b0b2502130321082b5807350b2b05221b0b250b13070b3b0735073875350b253b870b887b3b183) = box12271_12_gram15_run0 :=
  box12271_12_gram15_run0_eq

def box12271_12_gram15 : Tree 12 := .close 26 0xb280b230321032b882b5b28582b0b2502130321082b5807350b2b05221b0b250b13070b3b0735073875350b253b870b887b3b183
private theorem box12271_12_gram15_checked : box12271_12_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram15_run (by decide +kernel)

def box12271_12_gram11 : Tree 12 := .split 0 0x0 3 11 (-170255231025965) box12271_12_gram12 box12271_12_gram15
private theorem box12271_12_gram11_checked : box12271_12_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram11_run box12271_12_gram11_left_eq box12271_12_gram11_right_eq box12271_12_gram12_checked box12271_12_gram15_checked

private def box12271_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram10_right.bind (run row12271Orientation.signs 4 0x50b2b25050b250b8))).map Grid.toRows)
private def box12271_12_gram16_run0 : Option (Grid 12) := box12271_12_gram16_run0Rows.map Grid.ofRows
private theorem box12271_12_gram16_run0_eq : (box12271_12_gram10_right.bind (run row12271Orientation.signs 4 0x50b2b25050b250b8)) = box12271_12_gram16_run0 := by decide +kernel

private theorem box12271_12_gram16_run : box12271_12_gram10_right.bind (run row12271Orientation.signs 4 0x50b2b25050b250b8) = box12271_12_gram16_run0 :=
  box12271_12_gram16_run0_eq

private def box12271_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram16_run0 0 0 3 11 (-170255231025965) false).map Grid.toRows)
private def box12271_12_gram16_left : Option (Grid 12) := box12271_12_gram16_leftRows.map Grid.ofRows
private theorem box12271_12_gram16_left_eq : splitChild? row12271Orientation.signs box12271_12_gram16_run0 0 0 3 11 (-170255231025965) false = box12271_12_gram16_left := by decide +kernel

private def box12271_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram16_run0 0 0 3 11 (-170255231025965) true).map Grid.toRows)
private def box12271_12_gram16_right : Option (Grid 12) := box12271_12_gram16_rightRows.map Grid.ofRows
private theorem box12271_12_gram16_right_eq : splitChild? row12271Orientation.signs box12271_12_gram16_run0 0 0 3 11 (-170255231025965) true = box12271_12_gram16_right := by decide +kernel

private def box12271_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram16_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3))).map Grid.toRows)
private def box12271_12_gram17_run0 : Option (Grid 12) := box12271_12_gram17_run0Rows.map Grid.ofRows
private theorem box12271_12_gram17_run0_eq : (box12271_12_gram16_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3)) = box12271_12_gram17_run0 := by decide +kernel

private theorem box12271_12_gram17_run : box12271_12_gram16_left.bind (run row12271Orientation.signs 5 0xa0838173a3b787b3a0b3) = box12271_12_gram17_run0 :=
  box12271_12_gram17_run0_eq

private def box12271_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram17_run0 0 0 0 11 (-4862925524397) false).map Grid.toRows)
private def box12271_12_gram17_left : Option (Grid 12) := box12271_12_gram17_leftRows.map Grid.ofRows
private theorem box12271_12_gram17_left_eq : splitChild? row12271Orientation.signs box12271_12_gram17_run0 0 0 0 11 (-4862925524397) false = box12271_12_gram17_left := by decide +kernel

private def box12271_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram17_run0 0 0 0 11 (-4862925524397) true).map Grid.toRows)
private def box12271_12_gram17_right : Option (Grid 12) := box12271_12_gram17_rightRows.map Grid.ofRows
private theorem box12271_12_gram17_right_eq : splitChild? row12271Orientation.signs box12271_12_gram17_run0 0 0 0 11 (-4862925524397) true = box12271_12_gram17_right := by decide +kernel

private def box12271_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram17_left.bind (run row12271Orientation.signs 32 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b120321032b892b682b5b285a18391b281b282b02130321032b892b682b5b285b18382b081b021b082b5b285b18382b081b0b25050b882b5b285b18350b282b0b250b130))).map Grid.toRows)
private def box12271_12_gram18_run0 : Option (Grid 12) := box12271_12_gram18_run0Rows.map Grid.ofRows
private theorem box12271_12_gram18_run0_eq : (box12271_12_gram17_left.bind (run row12271Orientation.signs 32 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b120321032b892b682b5b285a18391b281b282b02130321032b892b682b5b285b18382b081b021b082b5b285b18382b081b0b25050b882b5b285b18350b282b0b250b130)) = box12271_12_gram18_run0 := by decide +kernel

private def box12271_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram18_run0.bind (run row12271Orientation.signs 32 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b1203210))).map Grid.toRows)
private def box12271_12_gram18_run32 : Option (Grid 12) := box12271_12_gram18_run32Rows.map Grid.ofRows
private theorem box12271_12_gram18_run32_eq : (box12271_12_gram18_run0.bind (run row12271Orientation.signs 32 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b1203210)) = box12271_12_gram18_run32 := by decide +kernel

private def box12271_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram18_run32.bind (run row12271Orientation.signs 10 0xb1a7b19691a4a194a183a9b291b281b292b1a941))).map Grid.toRows)
private def box12271_12_gram18_run64 : Option (Grid 12) := box12271_12_gram18_run64Rows.map Grid.ofRows
private theorem box12271_12_gram18_run64_eq : (box12271_12_gram18_run32.bind (run row12271Orientation.signs 10 0xb1a7b19691a4a194a183a9b291b281b292b1a941)) = box12271_12_gram18_run64 := by decide +kernel

private theorem box12271_12_gram18_run : box12271_12_gram17_left.bind (run row12271Orientation.signs 74 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b120321032b892b682b5b285a18391b281b282b02130321032b892b682b5b285b18382b081b021b082b5b285b18382b081b0b25050b882b5b285b18350b282b0b250b130) = box12271_12_gram18_run64 :=
  run_from_eq row12271Orientation.signs 32 42 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b120321032b892b682b5b285a18391b281b282b02130321032b892b682b5b285b18382b081b021b082b5b285b18382b081b0b25050b882b5b285b18350b282b0b250b130 box12271_12_gram18_run0_eq (run_from_eq row12271Orientation.signs 32 10 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b1203210 box12271_12_gram18_run32_eq (box12271_12_gram18_run64_eq))

def box12271_12_gram18 : Tree 12 := .close 74 0xb1a7b19691a4a194a183a9b291b281b292b1a941a241a2b091b061b0b690b9802130321042b961b932b892b6429682b5b285b1a4a194a183a08381b290b280b260b2b13292b190b1a941903182b02130b120321032b892b682b5b285a18391b281b282b02130321032b892b682b5b285b18382b081b021b082b5b285b18382b081b0b25050b882b5b285b18350b282b0b250b130
private theorem box12271_12_gram18_checked : box12271_12_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram18_run (by decide +kernel)

private def box12271_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram17_right.bind (run row12271Orientation.signs 32 0x91a4a18391b2a9b0b98090b121b0b12092b6b28591b290b292b182b081b021b0b12092b682b5b28582b082b5b28582b0b25090b850b882b5b285a0b382b0b250b130))).map Grid.toRows)
private def box12271_12_gram19_run0 : Option (Grid 12) := box12271_12_gram19_run0Rows.map Grid.ofRows
private theorem box12271_12_gram19_run0_eq : (box12271_12_gram17_right.bind (run row12271Orientation.signs 32 0x91a4a18391b2a9b0b98090b121b0b12092b6b28591b290b292b182b081b021b0b12092b682b5b28582b082b5b28582b0b25090b850b882b5b285a0b382b0b250b130)) = box12271_12_gram19_run0 := by decide +kernel

private def box12271_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram19_run0.bind (run row12271Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12271_12_gram19_run32 : Option (Grid 12) := box12271_12_gram19_run32Rows.map Grid.ofRows
private theorem box12271_12_gram19_run32_eq : (box12271_12_gram19_run0.bind (run row12271Orientation.signs 1 0x91a4)) = box12271_12_gram19_run32 := by decide +kernel

private theorem box12271_12_gram19_run : box12271_12_gram17_right.bind (run row12271Orientation.signs 33 0x91a4a18391b2a9b0b98090b121b0b12092b6b28591b290b292b182b081b021b0b12092b682b5b28582b082b5b28582b0b25090b850b882b5b285a0b382b0b250b130) = box12271_12_gram19_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x91a4a18391b2a9b0b98090b121b0b12092b6b28591b290b292b182b081b021b0b12092b682b5b28582b082b5b28582b0b25090b850b882b5b285a0b382b0b250b130 box12271_12_gram19_run0_eq (box12271_12_gram19_run32_eq)

def box12271_12_gram19 : Tree 12 := .close 33 0x91a4a18391b2a9b0b98090b121b0b12092b6b28591b290b292b182b081b021b0b12092b682b5b28582b082b5b28582b0b25090b850b882b5b285a0b382b0b250b130
private theorem box12271_12_gram19_checked : box12271_12_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram19_run (by decide +kernel)

def box12271_12_gram17 : Tree 12 := .split 5 0xa0838173a3b787b3a0b3 0 11 (-4862925524397) box12271_12_gram18 box12271_12_gram19
private theorem box12271_12_gram17_checked : box12271_12_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram17_run box12271_12_gram17_left_eq box12271_12_gram17_right_eq box12271_12_gram18_checked box12271_12_gram19_checked

private def box12271_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram16_right.bind (run row12271Orientation.signs 8 0x70b8b1838173875353b8a3b763b787b3))).map Grid.toRows)
private def box12271_12_gram20_run0 : Option (Grid 12) := box12271_12_gram20_run0Rows.map Grid.ofRows
private theorem box12271_12_gram20_run0_eq : (box12271_12_gram16_right.bind (run row12271Orientation.signs 8 0x70b8b1838173875353b8a3b763b787b3)) = box12271_12_gram20_run0 := by decide +kernel

private theorem box12271_12_gram20_run : box12271_12_gram16_right.bind (run row12271Orientation.signs 8 0x70b8b1838173875353b8a3b763b787b3) = box12271_12_gram20_run0 :=
  box12271_12_gram20_run0_eq

private def box12271_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram20_run0 0 0 0 11 (-4862925524397) false).map Grid.toRows)
private def box12271_12_gram20_left : Option (Grid 12) := box12271_12_gram20_leftRows.map Grid.ofRows
private theorem box12271_12_gram20_left_eq : splitChild? row12271Orientation.signs box12271_12_gram20_run0 0 0 0 11 (-4862925524397) false = box12271_12_gram20_left := by decide +kernel

private def box12271_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram20_run0 0 0 0 11 (-4862925524397) true).map Grid.toRows)
private def box12271_12_gram20_right : Option (Grid 12) := box12271_12_gram20_rightRows.map Grid.ofRows
private theorem box12271_12_gram20_right_eq : splitChild? row12271Orientation.signs box12271_12_gram20_run0 0 0 0 11 (-4862925524397) true = box12271_12_gram20_right := by decide +kernel

private def box12271_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram20_left.bind (run row12271Orientation.signs 32 0x605363b260b250b2b2306520632032b850b882b5b28580736073705360b250b282b032b0321082b5b28570b382b021b0b25070b850b882b5b28550b282b0b250b130))).map Grid.toRows)
private def box12271_12_gram21_run0 : Option (Grid 12) := box12271_12_gram21_run0Rows.map Grid.ofRows
private theorem box12271_12_gram21_run0_eq : (box12271_12_gram20_left.bind (run row12271Orientation.signs 32 0x605363b260b250b2b2306520632032b850b882b5b28580736073705360b250b282b032b0321082b5b28570b382b021b0b25070b850b882b5b28550b282b0b250b130)) = box12271_12_gram21_run0 := by decide +kernel

private def box12271_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram21_run0.bind (run row12271Orientation.signs 1 0x6053))).map Grid.toRows)
private def box12271_12_gram21_run32 : Option (Grid 12) := box12271_12_gram21_run32Rows.map Grid.ofRows
private theorem box12271_12_gram21_run32_eq : (box12271_12_gram21_run0.bind (run row12271Orientation.signs 1 0x6053)) = box12271_12_gram21_run32 := by decide +kernel

private theorem box12271_12_gram21_run : box12271_12_gram20_left.bind (run row12271Orientation.signs 33 0x605363b260b250b2b2306520632032b850b882b5b28580736073705360b250b282b032b0321082b5b28570b382b021b0b25070b850b882b5b28550b282b0b250b130) = box12271_12_gram21_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x605363b260b250b2b2306520632032b850b882b5b28580736073705360b250b282b032b0321082b5b28570b382b021b0b25070b850b882b5b28550b282b0b250b130 box12271_12_gram21_run0_eq (box12271_12_gram21_run32_eq)

def box12271_12_gram21 : Tree 12 := .close 33 0x605363b260b250b2b2306520632032b850b882b5b28580736073705360b250b282b032b0321082b5b28570b382b021b0b25070b850b882b5b28550b282b0b250b130
private theorem box12271_12_gram21_checked : box12271_12_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram21_run (by decide +kernel)

private def box12271_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram20_right.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b28560b2903182b02130321032b882b5b28591b282b02130b120321032b892b682b5b28582b0213032b882b5b28582b0b25050b882b5b285a0b350b282b0b250b130))).map Grid.toRows)
private def box12271_12_gram22_run0 : Option (Grid 12) := box12271_12_gram22_run0Rows.map Grid.ofRows
private theorem box12271_12_gram22_run0_eq : (box12271_12_gram20_right.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b28560b2903182b02130321032b882b5b28591b282b02130b120321032b892b682b5b28582b0213032b882b5b28582b0b25050b882b5b285a0b350b282b0b250b130)) = box12271_12_gram22_run0 := by decide +kernel

private def box12271_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram22_run0.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b285))).map Grid.toRows)
private def box12271_12_gram22_run32 : Option (Grid 12) := box12271_12_gram22_run32Rows.map Grid.ofRows
private theorem box12271_12_gram22_run32_eq : (box12271_12_gram22_run0.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b285)) = box12271_12_gram22_run32 := by decide +kernel

private def box12271_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram22_run32.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b0))).map Grid.toRows)
private def box12271_12_gram22_run64 : Option (Grid 12) := box12271_12_gram22_run64Rows.map Grid.ofRows
private theorem box12271_12_gram22_run64_eq : (box12271_12_gram22_run32.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b0)) = box12271_12_gram22_run64 := by decide +kernel

private def box12271_12_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram22_run64.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b2))).map Grid.toRows)
private def box12271_12_gram22_run96 : Option (Grid 12) := box12271_12_gram22_run96Rows.map Grid.ofRows
private theorem box12271_12_gram22_run96_eq : (box12271_12_gram22_run64.bind (run row12271Orientation.signs 32 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b2)) = box12271_12_gram22_run96 := by decide +kernel

private def box12271_12_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram22_run96.bind (run row12271Orientation.signs 3 0xa0b1b0a1a0b9))).map Grid.toRows)
private def box12271_12_gram22_run128 : Option (Grid 12) := box12271_12_gram22_run128Rows.map Grid.ofRows
private theorem box12271_12_gram22_run128_eq : (box12271_12_gram22_run96.bind (run row12271Orientation.signs 3 0xa0b1b0a1a0b9)) = box12271_12_gram22_run128 := by decide +kernel

private theorem box12271_12_gram22_run : box12271_12_gram20_right.bind (run row12271Orientation.signs 131 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b28560b2903182b02130321032b882b5b28591b282b02130b120321032b892b682b5b28582b0213032b882b5b28582b0b25050b882b5b285a0b350b282b0b250b130) = box12271_12_gram22_run128 :=
  run_from_eq row12271Orientation.signs 32 99 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b28560b2903182b02130321032b882b5b28591b282b02130b120321032b892b682b5b28582b0213032b882b5b28582b0b25050b882b5b285a0b350b282b0b250b130 box12271_12_gram22_run0_eq (run_from_eq row12271Orientation.signs 32 67 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b285 box12271_12_gram22_run32_eq (run_from_eq row12271Orientation.signs 32 35 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b0 box12271_12_gram22_run64_eq (run_from_eq row12271Orientation.signs 32 3 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b2 box12271_12_gram22_run96_eq (box12271_12_gram22_run128_eq))))

def box12271_12_gram22 : Tree 12 := .close 131 0xa0b1b0a1a0b990b6b176b1a461a4a194a183a6738163a06363b291b292b1a0b190b1a94186b091b061b0b490b9802130321064b992b6b176b28561a4a194a183a673816363b291b290b260b292b190b1a941403186b082b061b0b9802130321032b892b6b17682b5b28561a4a194a183a673816363b290b260b290b14391a941903186b082b061b021306320321032b893b792b682b5b285a194a983a183816393b291b260b292b197b086b082b061b0b130613021306320b120321032b892b690b682b5b28560b2903182b02130321032b882b5b28591b282b02130b120321032b892b682b5b28582b0213032b882b5b28582b0b25050b882b5b285a0b350b282b0b250b130
private theorem box12271_12_gram22_checked : box12271_12_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram22_run (by decide +kernel)

def box12271_12_gram20 : Tree 12 := .split 8 0x70b8b1838173875353b8a3b763b787b3 0 11 (-4862925524397) box12271_12_gram21 box12271_12_gram22
private theorem box12271_12_gram20_checked : box12271_12_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram20_run box12271_12_gram20_left_eq box12271_12_gram20_right_eq box12271_12_gram21_checked box12271_12_gram22_checked

def box12271_12_gram16 : Tree 12 := .split 4 0x50b2b25050b250b8 3 11 (-170255231025965) box12271_12_gram17 box12271_12_gram20
private theorem box12271_12_gram16_checked : box12271_12_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram16_run box12271_12_gram16_left_eq box12271_12_gram16_right_eq box12271_12_gram17_checked box12271_12_gram20_checked

def box12271_12_gram10 : Tree 12 := .split 0 0x0 0 11 (-28579978352512) box12271_12_gram11 box12271_12_gram16
private theorem box12271_12_gram10_checked : box12271_12_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram10_run box12271_12_gram10_left_eq box12271_12_gram10_right_eq box12271_12_gram11_checked box12271_12_gram16_checked

private def box12271_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram9_right.bind (run row12271Orientation.signs 8 0x53b8b38660b3607363b870b863b787b3))).map Grid.toRows)
private def box12271_12_gram23_run0 : Option (Grid 12) := box12271_12_gram23_run0Rows.map Grid.ofRows
private theorem box12271_12_gram23_run0_eq : (box12271_12_gram9_right.bind (run row12271Orientation.signs 8 0x53b8b38660b3607363b870b863b787b3)) = box12271_12_gram23_run0 := by decide +kernel

private theorem box12271_12_gram23_run : box12271_12_gram9_right.bind (run row12271Orientation.signs 8 0x53b8b38660b3607363b870b863b787b3) = box12271_12_gram23_run0 :=
  box12271_12_gram23_run0_eq

private def box12271_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram23_run0 0 0 0 11 (-28579978352512) false).map Grid.toRows)
private def box12271_12_gram23_left : Option (Grid 12) := box12271_12_gram23_leftRows.map Grid.ofRows
private theorem box12271_12_gram23_left_eq : splitChild? row12271Orientation.signs box12271_12_gram23_run0 0 0 0 11 (-28579978352512) false = box12271_12_gram23_left := by decide +kernel

private def box12271_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_12_gram23_run0 0 0 0 11 (-28579978352512) true).map Grid.toRows)
private def box12271_12_gram23_right : Option (Grid 12) := box12271_12_gram23_rightRows.map Grid.ofRows
private theorem box12271_12_gram23_right_eq : splitChild? row12271Orientation.signs box12271_12_gram23_run0 0 0 0 11 (-28579978352512) true = box12271_12_gram23_right := by decide +kernel

private def box12271_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram23_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0))).map Grid.toRows)
private def box12271_12_gram24_run0 : Option (Grid 12) := box12271_12_gram24_run0Rows.map Grid.ofRows
private theorem box12271_12_gram24_run0_eq : (box12271_12_gram23_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0)) = box12271_12_gram24_run0 := by decide +kernel

private theorem box12271_12_gram24_run : box12271_12_gram23_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0) = box12271_12_gram24_run0 :=
  box12271_12_gram24_run0_eq

def box12271_12_gram24 : Tree 12 := .close 5 0x605250b865b360b363b0
private theorem box12271_12_gram24_checked : box12271_12_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_12_gram24_run (by decide +kernel)

private def box12271_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_12_gram23_right.bind (run row12271Orientation.signs 5 0xb630605250b865b363b0))).map Grid.toRows)
private def box12271_12_gram25_run0 : Option (Grid 12) := box12271_12_gram25_run0Rows.map Grid.ofRows
private theorem box12271_12_gram25_run0_eq : (box12271_12_gram23_right.bind (run row12271Orientation.signs 5 0xb630605250b865b363b0)) = box12271_12_gram25_run0 := by decide +kernel

private theorem box12271_12_gram25_run : box12271_12_gram23_right.bind (run row12271Orientation.signs 5 0xb630605250b865b363b0) = box12271_12_gram25_run0 :=
  box12271_12_gram25_run0_eq

def box12271_12_gram25 : Tree 12 := .close 5 0xb630605250b865b363b0
private theorem box12271_12_gram25_checked : box12271_12_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box12271_12_gram25_run (by decide +kernel)

def box12271_12_gram23 : Tree 12 := .split 8 0x53b8b38660b3607363b870b863b787b3 0 11 (-28579978352512) box12271_12_gram24 box12271_12_gram25
private theorem box12271_12_gram23_checked : box12271_12_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram23_run box12271_12_gram23_left_eq box12271_12_gram23_right_eq box12271_12_gram24_checked box12271_12_gram25_checked

def box12271_12_gram9 : Tree 12 := .split 0 0x0 3 11 (-131919912123289) box12271_12_gram10 box12271_12_gram23
private theorem box12271_12_gram9_checked : box12271_12_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_12_gram9_run box12271_12_gram9_left_eq box12271_12_gram9_right_eq box12271_12_gram10_checked box12271_12_gram23_checked

def box12271_12_gram1 : Tree 12 := .split 0 0x0 0 11 (-76014084008742) box12271_12_gram2 box12271_12_gram9
theorem box12271_12_gram1_checked : box12271_12_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_12_gram1_run box12271_12_gram1_left_eq box12271_12_gram1_right_eq box12271_12_gram2_checked box12271_12_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
