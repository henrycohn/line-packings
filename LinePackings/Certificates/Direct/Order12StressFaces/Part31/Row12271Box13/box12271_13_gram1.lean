module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box13.Bounds

/-! # Gram checks for row 12271 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12271_13_gram1_run : box12271_13_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram0_left

private def box12271_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram0_left 0 0 0 11 (-74934603142841) false).map Grid.toRows)
private def box12271_13_gram1_left : Option (Grid 12) := box12271_13_gram1_leftRows.map Grid.ofRows
private theorem box12271_13_gram1_left_eq : splitChild? row12271Orientation.signs box12271_13_gram0_left 0 0 0 11 (-74934603142841) false = box12271_13_gram1_left := by decide +kernel

private def box12271_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram0_left 0 0 0 11 (-74934603142841) true).map Grid.toRows)
private def box12271_13_gram1_right : Option (Grid 12) := box12271_13_gram1_rightRows.map Grid.ofRows
private theorem box12271_13_gram1_right_eq : splitChild? row12271Orientation.signs box12271_13_gram0_left 0 0 0 11 (-74934603142841) true = box12271_13_gram1_right := by decide +kernel

private theorem box12271_13_gram2_run : box12271_13_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram1_left

private def box12271_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram1_left 0 0 3 11 (-140578987853999) false).map Grid.toRows)
private def box12271_13_gram2_left : Option (Grid 12) := box12271_13_gram2_leftRows.map Grid.ofRows
private theorem box12271_13_gram2_left_eq : splitChild? row12271Orientation.signs box12271_13_gram1_left 0 0 3 11 (-140578987853999) false = box12271_13_gram2_left := by decide +kernel

private def box12271_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram1_left 0 0 3 11 (-140578987853999) true).map Grid.toRows)
private def box12271_13_gram2_right : Option (Grid 12) := box12271_13_gram2_rightRows.map Grid.ofRows
private theorem box12271_13_gram2_right_eq : splitChild? row12271Orientation.signs box12271_13_gram1_left 0 0 3 11 (-140578987853999) true = box12271_13_gram2_right := by decide +kernel

private theorem box12271_13_gram3_run : box12271_13_gram2_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram2_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram2_left

private def box12271_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram2_left 0 0 0 11 (-122250367972577) false).map Grid.toRows)
private def box12271_13_gram3_left : Option (Grid 12) := box12271_13_gram3_leftRows.map Grid.ofRows
private theorem box12271_13_gram3_left_eq : splitChild? row12271Orientation.signs box12271_13_gram2_left 0 0 0 11 (-122250367972577) false = box12271_13_gram3_left := by decide +kernel

private def box12271_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram2_left 0 0 0 11 (-122250367972577) true).map Grid.toRows)
private def box12271_13_gram3_right : Option (Grid 12) := box12271_13_gram3_rightRows.map Grid.ofRows
private theorem box12271_13_gram3_right_eq : splitChild? row12271Orientation.signs box12271_13_gram2_left 0 0 0 11 (-122250367972577) true = box12271_13_gram3_right := by decide +kernel

private def box12271_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram3_left.bind (run row12271Orientation.signs 12 0xb07370b272b121b0b1302130b2103210b07370b221b0b130))).map Grid.toRows)
private def box12271_13_gram4_run0 : Option (Grid 12) := box12271_13_gram4_run0Rows.map Grid.ofRows
private theorem box12271_13_gram4_run0_eq : (box12271_13_gram3_left.bind (run row12271Orientation.signs 12 0xb07370b272b121b0b1302130b2103210b07370b221b0b130)) = box12271_13_gram4_run0 := by decide +kernel

private theorem box12271_13_gram4_run : box12271_13_gram3_left.bind (run row12271Orientation.signs 12 0xb07370b272b121b0b1302130b2103210b07370b221b0b130) = box12271_13_gram4_run0 :=
  box12271_13_gram4_run0_eq

def box12271_13_gram4 : Tree 12 := .close 12 0xb07370b272b121b0b1302130b2103210b07370b221b0b130
private theorem box12271_13_gram4_checked : box12271_13_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram4_run (by decide +kernel)

private theorem box12271_13_gram5_run : box12271_13_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram3_right

private def box12271_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram3_right 0 0 3 11 (-174769486844786) false).map Grid.toRows)
private def box12271_13_gram5_left : Option (Grid 12) := box12271_13_gram5_leftRows.map Grid.ofRows
private theorem box12271_13_gram5_left_eq : splitChild? row12271Orientation.signs box12271_13_gram3_right 0 0 3 11 (-174769486844786) false = box12271_13_gram5_left := by decide +kernel

private def box12271_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram3_right 0 0 3 11 (-174769486844786) true).map Grid.toRows)
private def box12271_13_gram5_right : Option (Grid 12) := box12271_13_gram5_rightRows.map Grid.ofRows
private theorem box12271_13_gram5_right_eq : splitChild? row12271Orientation.signs box12271_13_gram3_right 0 0 3 11 (-174769486844786) true = box12271_13_gram5_right := by decide +kernel

private def box12271_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram5_left.bind (run row12271Orientation.signs 29 0x51b0b1808130513050b880b580a38173a073705350b2b05287b051b0b250a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130))).map Grid.toRows)
private def box12271_13_gram6_run0 : Option (Grid 12) := box12271_13_gram6_run0Rows.map Grid.ofRows
private theorem box12271_13_gram6_run0_eq : (box12271_13_gram5_left.bind (run row12271Orientation.signs 29 0x51b0b1808130513050b880b580a38173a073705350b2b05287b051b0b250a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130)) = box12271_13_gram6_run0 := by decide +kernel

private theorem box12271_13_gram6_run : box12271_13_gram5_left.bind (run row12271Orientation.signs 29 0x51b0b1808130513050b880b580a38173a073705350b2b05287b051b0b250a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130) = box12271_13_gram6_run0 :=
  box12271_13_gram6_run0_eq

def box12271_13_gram6 : Tree 12 := .close 29 0x51b0b1808130513050b880b580a38173a073705350b2b05287b051b0b250a0b770b3b073507370b87083875350b2a041b21053b8a3b787b3b130
private theorem box12271_13_gram6_checked : box12271_13_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram6_run (by decide +kernel)

private def box12271_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3))).map Grid.toRows)
private def box12271_13_gram7_run0 : Option (Grid 12) := box12271_13_gram7_run0Rows.map Grid.ofRows
private theorem box12271_13_gram7_run0_eq : (box12271_13_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3)) = box12271_13_gram7_run0 := by decide +kernel

private theorem box12271_13_gram7_run : box12271_13_gram5_right.bind (run row12271Orientation.signs 4 0xb07370b8708387b3) = box12271_13_gram7_run0 :=
  box12271_13_gram7_run0_eq

def box12271_13_gram7 : Tree 12 := .close 4 0xb07370b8708387b3
private theorem box12271_13_gram7_checked : box12271_13_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram7_run (by decide +kernel)

def box12271_13_gram5 : Tree 12 := .split 0 0x0 3 11 (-174769486844786) box12271_13_gram6 box12271_13_gram7
private theorem box12271_13_gram5_checked : box12271_13_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram5_run box12271_13_gram5_left_eq box12271_13_gram5_right_eq box12271_13_gram6_checked box12271_13_gram7_checked

def box12271_13_gram3 : Tree 12 := .split 0 0x0 0 11 (-122250367972577) box12271_13_gram4 box12271_13_gram5
private theorem box12271_13_gram3_checked : box12271_13_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram3_run box12271_13_gram3_left_eq box12271_13_gram3_right_eq box12271_13_gram4_checked box12271_13_gram5_checked

private def box12271_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083))).map Grid.toRows)
private def box12271_13_gram8_run0 : Option (Grid 12) := box12271_13_gram8_run0Rows.map Grid.ofRows
private theorem box12271_13_gram8_run0_eq : (box12271_13_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083)) = box12271_13_gram8_run0 := by decide +kernel

private theorem box12271_13_gram8_run : box12271_13_gram2_right.bind (run row12271Orientation.signs 9 0xb06363b0b360b63060b3b38063b863b7b083) = box12271_13_gram8_run0 :=
  box12271_13_gram8_run0_eq

def box12271_13_gram8 : Tree 12 := .close 9 0xb06363b0b360b63060b3b38063b863b7b083
private theorem box12271_13_gram8_checked : box12271_13_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram8_run (by decide +kernel)

def box12271_13_gram2 : Tree 12 := .split 0 0x0 3 11 (-140578987853999) box12271_13_gram3 box12271_13_gram8
private theorem box12271_13_gram2_checked : box12271_13_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram2_run box12271_13_gram2_left_eq box12271_13_gram2_right_eq box12271_13_gram3_checked box12271_13_gram8_checked

private theorem box12271_13_gram9_run : box12271_13_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram1_right

private def box12271_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram1_right 0 0 3 11 (-132560542895747) false).map Grid.toRows)
private def box12271_13_gram9_left : Option (Grid 12) := box12271_13_gram9_leftRows.map Grid.ofRows
private theorem box12271_13_gram9_left_eq : splitChild? row12271Orientation.signs box12271_13_gram1_right 0 0 3 11 (-132560542895747) false = box12271_13_gram9_left := by decide +kernel

private def box12271_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram1_right 0 0 3 11 (-132560542895747) true).map Grid.toRows)
private def box12271_13_gram9_right : Option (Grid 12) := box12271_13_gram9_rightRows.map Grid.ofRows
private theorem box12271_13_gram9_right_eq : splitChild? row12271Orientation.signs box12271_13_gram1_right 0 0 3 11 (-132560542895747) true = box12271_13_gram9_right := by decide +kernel

private theorem box12271_13_gram10_run : box12271_13_gram9_left.bind (run row12271Orientation.signs 0 0x0) = box12271_13_gram9_left :=
  run_from_zero row12271Orientation.signs 0 box12271_13_gram9_left

private def box12271_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram9_left 0 0 0 11 (-27618838313106) false).map Grid.toRows)
private def box12271_13_gram10_left : Option (Grid 12) := box12271_13_gram10_leftRows.map Grid.ofRows
private theorem box12271_13_gram10_left_eq : splitChild? row12271Orientation.signs box12271_13_gram9_left 0 0 0 11 (-27618838313106) false = box12271_13_gram10_left := by decide +kernel

private def box12271_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram9_left 0 0 0 11 (-27618838313106) true).map Grid.toRows)
private def box12271_13_gram10_right : Option (Grid 12) := box12271_13_gram10_rightRows.map Grid.ofRows
private theorem box12271_13_gram10_right_eq : splitChild? row12271Orientation.signs box12271_13_gram9_left 0 0 0 11 (-27618838313106) true = box12271_13_gram10_right := by decide +kernel

private def box12271_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2))).map Grid.toRows)
private def box12271_13_gram11_run0 : Option (Grid 12) := box12271_13_gram11_run0Rows.map Grid.ofRows
private theorem box12271_13_gram11_run0_eq : (box12271_13_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2)) = box12271_13_gram11_run0 := by decide +kernel

private theorem box12271_13_gram11_run : box12271_13_gram10_left.bind (run row12271Orientation.signs 2 0x50b850b2) = box12271_13_gram11_run0 :=
  box12271_13_gram11_run0_eq

private def box12271_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram11_run0 0 0 3 11 (-170760264365660) false).map Grid.toRows)
private def box12271_13_gram11_left : Option (Grid 12) := box12271_13_gram11_leftRows.map Grid.ofRows
private theorem box12271_13_gram11_left_eq : splitChild? row12271Orientation.signs box12271_13_gram11_run0 0 0 3 11 (-170760264365660) false = box12271_13_gram11_left := by decide +kernel

private def box12271_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram11_run0 0 0 3 11 (-170760264365660) true).map Grid.toRows)
private def box12271_13_gram11_right : Option (Grid 12) := box12271_13_gram11_rightRows.map Grid.ofRows
private theorem box12271_13_gram11_right_eq : splitChild? row12271Orientation.signs box12271_13_gram11_run0 0 0 3 11 (-170760264365660) true = box12271_13_gram11_right := by decide +kernel

private def box12271_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram11_left.bind (run row12271Orientation.signs 9 0xa04170b8b183a1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_13_gram12_run0 : Option (Grid 12) := box12271_13_gram12_run0Rows.map Grid.ofRows
private theorem box12271_13_gram12_run0_eq : (box12271_13_gram11_left.bind (run row12271Orientation.signs 9 0xa04170b8b183a1838173875353b8a3b787b3)) = box12271_13_gram12_run0 := by decide +kernel

private theorem box12271_13_gram12_run : box12271_13_gram11_left.bind (run row12271Orientation.signs 9 0xa04170b8b183a1838173875353b8a3b787b3) = box12271_13_gram12_run0 :=
  box12271_13_gram12_run0_eq

private def box12271_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram12_run0 0 0 0 11 (-51276720727974) false).map Grid.toRows)
private def box12271_13_gram12_left : Option (Grid 12) := box12271_13_gram12_leftRows.map Grid.ofRows
private theorem box12271_13_gram12_left_eq : splitChild? row12271Orientation.signs box12271_13_gram12_run0 0 0 0 11 (-51276720727974) false = box12271_13_gram12_left := by decide +kernel

private def box12271_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram12_run0 0 0 0 11 (-51276720727974) true).map Grid.toRows)
private def box12271_13_gram12_right : Option (Grid 12) := box12271_13_gram12_rightRows.map Grid.ofRows
private theorem box12271_13_gram12_right_eq : splitChild? row12271Orientation.signs box12271_13_gram12_run0 0 0 0 11 (-51276720727974) true = box12271_13_gram12_right := by decide +kernel

private def box12271_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram12_left.bind (run row12271Orientation.signs 28 0xb08282b082b5b28580a3a073705350b282b082b5b28582b0b25050b2b25082b550b2b25050b2b25050b2b250a08770b3507350b270b1b130))).map Grid.toRows)
private def box12271_13_gram13_run0 : Option (Grid 12) := box12271_13_gram13_run0Rows.map Grid.ofRows
private theorem box12271_13_gram13_run0_eq : (box12271_13_gram12_left.bind (run row12271Orientation.signs 28 0xb08282b082b5b28580a3a073705350b282b082b5b28582b0b25050b2b25082b550b2b25050b2b25050b2b250a08770b3507350b270b1b130)) = box12271_13_gram13_run0 := by decide +kernel

private theorem box12271_13_gram13_run : box12271_13_gram12_left.bind (run row12271Orientation.signs 28 0xb08282b082b5b28580a3a073705350b282b082b5b28582b0b25050b2b25082b550b2b25050b2b25050b2b250a08770b3507350b270b1b130) = box12271_13_gram13_run0 :=
  box12271_13_gram13_run0_eq

def box12271_13_gram13 : Tree 12 := .close 28 0xb08282b082b5b28580a3a073705350b282b082b5b28582b0b25050b2b25082b550b2b25050b2b25050b2b250a08770b3507350b270b1b130
private theorem box12271_13_gram13_checked : box12271_13_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram13_run (by decide +kernel)

private def box12271_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram12_right.bind (run row12271Orientation.signs 32 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b892b682b5b285b1a4a18381b280b260b2b13282b02130321032b882b5b28582b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_13_gram14_run0 : Option (Grid 12) := box12271_13_gram14_run0Rows.map Grid.ofRows
private theorem box12271_13_gram14_run0_eq : (box12271_13_gram12_right.bind (run row12271Orientation.signs 32 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b892b682b5b285b1a4a18381b280b260b2b13282b02130321032b882b5b28582b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b250b130)) = box12271_13_gram14_run0 := by decide +kernel

private def box12271_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram14_run0.bind (run row12271Orientation.signs 15 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b8))).map Grid.toRows)
private def box12271_13_gram14_run32 : Option (Grid 12) := box12271_13_gram14_run32Rows.map Grid.ofRows
private theorem box12271_13_gram14_run32_eq : (box12271_13_gram14_run0.bind (run row12271Orientation.signs 15 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b8)) = box12271_13_gram14_run32 := by decide +kernel

private theorem box12271_13_gram14_run : box12271_13_gram12_right.bind (run row12271Orientation.signs 47 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b892b682b5b285b1a4a18381b280b260b2b13282b02130321032b882b5b28582b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b250b130) = box12271_13_gram14_run32 :=
  run_from_eq row12271Orientation.signs 32 15 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b892b682b5b285b1a4a18381b280b260b2b13282b02130321032b882b5b28582b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b250b130 box12271_13_gram14_run0_eq (box12271_13_gram14_run32_eq)

def box12271_13_gram14 : Tree 12 := .close 47 0xb196b1a4a18391b261b2b192b98292b182b0b180813061302130321032b892b682b5b285b1a4a18381b280b260b2b13282b02130321032b882b5b28582b02130321032b882b5b28582b021b082b5b28582b0b25050b882b550b2b250b130
private theorem box12271_13_gram14_checked : box12271_13_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram14_run (by decide +kernel)

def box12271_13_gram12 : Tree 12 := .split 9 0xa04170b8b183a1838173875353b8a3b787b3 0 11 (-51276720727974) box12271_13_gram13 box12271_13_gram14
private theorem box12271_13_gram12_checked : box12271_13_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram12_run box12271_13_gram12_left_eq box12271_13_gram12_right_eq box12271_13_gram13_checked box12271_13_gram14_checked

private def box12271_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram11_right.bind (run row12271Orientation.signs 30 0x532032b882b5b28550b2503282b032b03270723032b882b5b285705350b282b0b25082b550b2b250807350b2b052b25070b35073875353b870b887b3))).map Grid.toRows)
private def box12271_13_gram15_run0 : Option (Grid 12) := box12271_13_gram15_run0Rows.map Grid.ofRows
private theorem box12271_13_gram15_run0_eq : (box12271_13_gram11_right.bind (run row12271Orientation.signs 30 0x532032b882b5b28550b2503282b032b03270723032b882b5b285705350b282b0b25082b550b2b250807350b2b052b25070b35073875353b870b887b3)) = box12271_13_gram15_run0 := by decide +kernel

private theorem box12271_13_gram15_run : box12271_13_gram11_right.bind (run row12271Orientation.signs 30 0x532032b882b5b28550b2503282b032b03270723032b882b5b285705350b282b0b25082b550b2b250807350b2b052b25070b35073875353b870b887b3) = box12271_13_gram15_run0 :=
  box12271_13_gram15_run0_eq

def box12271_13_gram15 : Tree 12 := .close 30 0x532032b882b5b28550b2503282b032b03270723032b882b5b285705350b282b0b25082b550b2b250807350b2b052b25070b35073875353b870b887b3
private theorem box12271_13_gram15_checked : box12271_13_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram15_run (by decide +kernel)

def box12271_13_gram11 : Tree 12 := .split 2 0x50b850b2 3 11 (-170760264365660) box12271_13_gram12 box12271_13_gram15
private theorem box12271_13_gram11_checked : box12271_13_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram11_run box12271_13_gram11_left_eq box12271_13_gram11_right_eq box12271_13_gram12_checked box12271_13_gram15_checked

private def box12271_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8))).map Grid.toRows)
private def box12271_13_gram16_run0 : Option (Grid 12) := box12271_13_gram16_run0Rows.map Grid.ofRows
private theorem box12271_13_gram16_run0_eq : (box12271_13_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8)) = box12271_13_gram16_run0 := by decide +kernel

private theorem box12271_13_gram16_run : box12271_13_gram10_right.bind (run row12271Orientation.signs 2 0x50b250b8) = box12271_13_gram16_run0 :=
  box12271_13_gram16_run0_eq

private def box12271_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram16_run0 0 0 3 11 (-170760264365660) false).map Grid.toRows)
private def box12271_13_gram16_left : Option (Grid 12) := box12271_13_gram16_leftRows.map Grid.ofRows
private theorem box12271_13_gram16_left_eq : splitChild? row12271Orientation.signs box12271_13_gram16_run0 0 0 3 11 (-170760264365660) false = box12271_13_gram16_left := by decide +kernel

private def box12271_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram16_run0 0 0 3 11 (-170760264365660) true).map Grid.toRows)
private def box12271_13_gram16_right : Option (Grid 12) := box12271_13_gram16_rightRows.map Grid.ofRows
private theorem box12271_13_gram16_right_eq : splitChild? row12271Orientation.signs box12271_13_gram16_run0 0 0 3 11 (-170760264365660) true = box12271_13_gram16_right := by decide +kernel

private def box12271_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram16_left.bind (run row12271Orientation.signs 2 0xa083a3b7))).map Grid.toRows)
private def box12271_13_gram17_run0 : Option (Grid 12) := box12271_13_gram17_run0Rows.map Grid.ofRows
private theorem box12271_13_gram17_run0_eq : (box12271_13_gram16_left.bind (run row12271Orientation.signs 2 0xa083a3b7)) = box12271_13_gram17_run0 := by decide +kernel

private theorem box12271_13_gram17_run : box12271_13_gram16_left.bind (run row12271Orientation.signs 2 0xa083a3b7) = box12271_13_gram17_run0 :=
  box12271_13_gram17_run0_eq

private def box12271_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram17_run0 0 0 0 11 (-3960955898238) false).map Grid.toRows)
private def box12271_13_gram17_left : Option (Grid 12) := box12271_13_gram17_leftRows.map Grid.ofRows
private theorem box12271_13_gram17_left_eq : splitChild? row12271Orientation.signs box12271_13_gram17_run0 0 0 0 11 (-3960955898238) false = box12271_13_gram17_left := by decide +kernel

private def box12271_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram17_run0 0 0 0 11 (-3960955898238) true).map Grid.toRows)
private def box12271_13_gram17_right : Option (Grid 12) := box12271_13_gram17_rightRows.map Grid.ofRows
private theorem box12271_13_gram17_right_eq : splitChild? row12271Orientation.signs box12271_13_gram17_run0 0 0 0 11 (-3960955898238) true = box12271_13_gram17_right := by decide +kernel

private def box12271_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram17_left.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b02130b120321032b892b682b5b28591b282b02130b120321032b892b682b5b28582b02130321032b882b5b28582b082b5b28582b0b25050b882b550b2b250b130))).map Grid.toRows)
private def box12271_13_gram18_run0 : Option (Grid 12) := box12271_13_gram18_run0Rows.map Grid.ofRows
private theorem box12271_13_gram18_run0_eq : (box12271_13_gram17_left.bind (run row12271Orientation.signs 32 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b02130b120321032b892b682b5b28591b282b02130b120321032b892b682b5b28582b02130321032b882b5b28582b082b5b28582b0b25050b882b550b2b250b130)) = box12271_13_gram18_run0 := by decide +kernel

private def box12271_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram18_run0.bind (run row12271Orientation.signs 19 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b0))).map Grid.toRows)
private def box12271_13_gram18_run32 : Option (Grid 12) := box12271_13_gram18_run32Rows.map Grid.ofRows
private theorem box12271_13_gram18_run32_eq : (box12271_13_gram18_run0.bind (run row12271Orientation.signs 19 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b0)) = box12271_13_gram18_run32 := by decide +kernel

private theorem box12271_13_gram18_run : box12271_13_gram17_left.bind (run row12271Orientation.signs 51 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b02130b120321032b892b682b5b28591b282b02130b120321032b892b682b5b28582b02130321032b882b5b28582b082b5b28582b0b25050b882b550b2b250b130) = box12271_13_gram18_run32 :=
  run_from_eq row12271Orientation.signs 32 19 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b02130b120321032b892b682b5b28591b282b02130b120321032b892b682b5b28582b02130321032b882b5b28582b082b5b28582b0b25050b882b550b2b250b130 box12271_13_gram18_run0_eq (box12271_13_gram18_run32_eq)

def box12271_13_gram18 : Tree 12 := .close 51 0x321021b932b892b682b5b98021303210b285b1a4a18391b281b290b280b292b190b1903182b02130b120321032b892b682b5b28591b282b02130b120321032b892b682b5b28582b02130321032b882b5b28582b082b5b28582b0b25050b882b550b2b250b130
private theorem box12271_13_gram18_checked : box12271_13_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram18_run (by decide +kernel)

private def box12271_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram17_right.bind (run row12271Orientation.signs 32 0xb19691a4a183a9b081b061b0b98090b260b290b1b12092b6b28591b290b292b182b021b0b12082b5b28582b082b5b28582b092b682b5b28582b0612082b5b28582b021b0b25050b882b5a0b3b130))).map Grid.toRows)
private def box12271_13_gram19_run0 : Option (Grid 12) := box12271_13_gram19_run0Rows.map Grid.ofRows
private theorem box12271_13_gram19_run0_eq : (box12271_13_gram17_right.bind (run row12271Orientation.signs 32 0xb19691a4a183a9b081b061b0b98090b260b290b1b12092b6b28591b290b292b182b021b0b12082b5b28582b082b5b28582b092b682b5b28582b0612082b5b28582b021b0b25050b882b5a0b3b130)) = box12271_13_gram19_run0 := by decide +kernel

private def box12271_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram19_run0.bind (run row12271Orientation.signs 7 0xb19691a4a183a9b081b061b0b980))).map Grid.toRows)
private def box12271_13_gram19_run32 : Option (Grid 12) := box12271_13_gram19_run32Rows.map Grid.ofRows
private theorem box12271_13_gram19_run32_eq : (box12271_13_gram19_run0.bind (run row12271Orientation.signs 7 0xb19691a4a183a9b081b061b0b980)) = box12271_13_gram19_run32 := by decide +kernel

private theorem box12271_13_gram19_run : box12271_13_gram17_right.bind (run row12271Orientation.signs 39 0xb19691a4a183a9b081b061b0b98090b260b290b1b12092b6b28591b290b292b182b021b0b12082b5b28582b082b5b28582b092b682b5b28582b0612082b5b28582b021b0b25050b882b5a0b3b130) = box12271_13_gram19_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0xb19691a4a183a9b081b061b0b98090b260b290b1b12092b6b28591b290b292b182b021b0b12082b5b28582b082b5b28582b092b682b5b28582b0612082b5b28582b021b0b25050b882b5a0b3b130 box12271_13_gram19_run0_eq (box12271_13_gram19_run32_eq)

def box12271_13_gram19 : Tree 12 := .close 39 0xb19691a4a183a9b081b061b0b98090b260b290b1b12092b6b28591b290b292b182b021b0b12082b5b28582b082b5b28582b092b682b5b28582b0612082b5b28582b021b0b25050b882b5a0b3b130
private theorem box12271_13_gram19_checked : box12271_13_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram19_run (by decide +kernel)

def box12271_13_gram17 : Tree 12 := .split 2 0xa083a3b7 0 11 (-3960955898238) box12271_13_gram18 box12271_13_gram19
private theorem box12271_13_gram17_checked : box12271_13_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram17_run box12271_13_gram17_left_eq box12271_13_gram17_right_eq box12271_13_gram18_checked box12271_13_gram19_checked

private def box12271_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram16_right.bind (run row12271Orientation.signs 9 0xb1838173875353b8a3b793b763b787b3a0b3))).map Grid.toRows)
private def box12271_13_gram20_run0 : Option (Grid 12) := box12271_13_gram20_run0Rows.map Grid.ofRows
private theorem box12271_13_gram20_run0_eq : (box12271_13_gram16_right.bind (run row12271Orientation.signs 9 0xb1838173875353b8a3b793b763b787b3a0b3)) = box12271_13_gram20_run0 := by decide +kernel

private theorem box12271_13_gram20_run : box12271_13_gram16_right.bind (run row12271Orientation.signs 9 0xb1838173875353b8a3b793b763b787b3a0b3) = box12271_13_gram20_run0 :=
  box12271_13_gram20_run0_eq

private def box12271_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram20_run0 0 0 0 11 (-3960955898238) false).map Grid.toRows)
private def box12271_13_gram20_left : Option (Grid 12) := box12271_13_gram20_leftRows.map Grid.ofRows
private theorem box12271_13_gram20_left_eq : splitChild? row12271Orientation.signs box12271_13_gram20_run0 0 0 0 11 (-3960955898238) false = box12271_13_gram20_left := by decide +kernel

private def box12271_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram20_run0 0 0 0 11 (-3960955898238) true).map Grid.toRows)
private def box12271_13_gram20_right : Option (Grid 12) := box12271_13_gram20_rightRows.map Grid.ofRows
private theorem box12271_13_gram20_right_eq : splitChild? row12271Orientation.signs box12271_13_gram20_run0 0 0 0 11 (-3960955898238) true = box12271_13_gram20_right := by decide +kernel

private def box12271_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram20_left.bind (run row12271Orientation.signs 32 0xa231213032b8a27682b5b285a194a983725393b291b2a6b0a2b082b032b02130321032b892b682b5b285a07360b282b02130321032b882b5b28570b382b021b0b25070b850b8a1b782b550b2b250b130))).map Grid.toRows)
private def box12271_13_gram21_run0 : Option (Grid 12) := box12271_13_gram21_run0Rows.map Grid.ofRows
private theorem box12271_13_gram21_run0_eq : (box12271_13_gram20_left.bind (run row12271Orientation.signs 32 0xa231213032b8a27682b5b285a194a983725393b291b2a6b0a2b082b032b02130321032b892b682b5b285a07360b282b02130321032b882b5b28570b382b021b0b25070b850b8a1b782b550b2b250b130)) = box12271_13_gram21_run0 := by decide +kernel

private def box12271_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram21_run0.bind (run row12271Orientation.signs 8 0xa231213032b8a27682b5b285a194a983))).map Grid.toRows)
private def box12271_13_gram21_run32 : Option (Grid 12) := box12271_13_gram21_run32Rows.map Grid.ofRows
private theorem box12271_13_gram21_run32_eq : (box12271_13_gram21_run0.bind (run row12271Orientation.signs 8 0xa231213032b8a27682b5b285a194a983)) = box12271_13_gram21_run32 := by decide +kernel

private theorem box12271_13_gram21_run : box12271_13_gram20_left.bind (run row12271Orientation.signs 40 0xa231213032b8a27682b5b285a194a983725393b291b2a6b0a2b082b032b02130321032b892b682b5b285a07360b282b02130321032b882b5b28570b382b021b0b25070b850b8a1b782b550b2b250b130) = box12271_13_gram21_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0xa231213032b8a27682b5b285a194a983725393b291b2a6b0a2b082b032b02130321032b892b682b5b285a07360b282b02130321032b882b5b28570b382b021b0b25070b850b8a1b782b550b2b250b130 box12271_13_gram21_run0_eq (box12271_13_gram21_run32_eq)

def box12271_13_gram21 : Tree 12 := .close 40 0xa231213032b8a27682b5b285a194a983725393b291b2a6b0a2b082b032b02130321032b892b682b5b285a07360b282b02130321032b882b5b28570b382b021b0b25070b850b8a1b782b550b2b250b130
private theorem box12271_13_gram21_checked : box12271_13_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram21_run (by decide +kernel)

private def box12271_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram20_right.bind (run row12271Orientation.signs 32 0x92b660b2b1323210b28582b02130321032b882b5b28582b02130321032b882b5b28582b0213032b882b5b28582b082b5b28582b082b5b28582b0b25050b882b5b250))).map Grid.toRows)
private def box12271_13_gram22_run0 : Option (Grid 12) := box12271_13_gram22_run0Rows.map Grid.ofRows
private theorem box12271_13_gram22_run0_eq : (box12271_13_gram20_right.bind (run row12271Orientation.signs 32 0x92b660b2b1323210b28582b02130321032b882b5b28582b02130321032b882b5b28582b0213032b882b5b28582b082b5b28582b082b5b28582b0b25050b882b5b250)) = box12271_13_gram22_run0 := by decide +kernel

private def box12271_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram22_run0.bind (run row12271Orientation.signs 1 0x92b6))).map Grid.toRows)
private def box12271_13_gram22_run32 : Option (Grid 12) := box12271_13_gram22_run32Rows.map Grid.ofRows
private theorem box12271_13_gram22_run32_eq : (box12271_13_gram22_run0.bind (run row12271Orientation.signs 1 0x92b6)) = box12271_13_gram22_run32 := by decide +kernel

private theorem box12271_13_gram22_run : box12271_13_gram20_right.bind (run row12271Orientation.signs 33 0x92b660b2b1323210b28582b02130321032b882b5b28582b02130321032b882b5b28582b0213032b882b5b28582b082b5b28582b082b5b28582b0b25050b882b5b250) = box12271_13_gram22_run32 :=
  run_from_eq row12271Orientation.signs 32 1 0x92b660b2b1323210b28582b02130321032b882b5b28582b02130321032b882b5b28582b0213032b882b5b28582b082b5b28582b082b5b28582b0b25050b882b5b250 box12271_13_gram22_run0_eq (box12271_13_gram22_run32_eq)

private def box12271_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram22_run32 0 0 3 11 (-151660403630704) false).map Grid.toRows)
private def box12271_13_gram22_left : Option (Grid 12) := box12271_13_gram22_leftRows.map Grid.ofRows
private theorem box12271_13_gram22_left_eq : splitChild? row12271Orientation.signs box12271_13_gram22_run32 0 0 3 11 (-151660403630704) false = box12271_13_gram22_left := by decide +kernel

private def box12271_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram22_run32 0 0 3 11 (-151660403630704) true).map Grid.toRows)
private def box12271_13_gram22_right : Option (Grid 12) := box12271_13_gram22_rightRows.map Grid.ofRows
private theorem box12271_13_gram22_right_eq : splitChild? row12271Orientation.signs box12271_13_gram22_run32 0 0 3 11 (-151660403630704) true = box12271_13_gram22_right := by decide +kernel

private def box12271_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram22_left.bind (run row12271Orientation.signs 27 0xa194a980a183a083a06363b291b290b290b1a94121306320321032b8a8b7a3b782b5a19487b3a0b3a18391b290b292b181b021b0b130))).map Grid.toRows)
private def box12271_13_gram23_run0 : Option (Grid 12) := box12271_13_gram23_run0Rows.map Grid.ofRows
private theorem box12271_13_gram23_run0_eq : (box12271_13_gram22_left.bind (run row12271Orientation.signs 27 0xa194a980a183a083a06363b291b290b290b1a94121306320321032b8a8b7a3b782b5a19487b3a0b3a18391b290b292b181b021b0b130)) = box12271_13_gram23_run0 := by decide +kernel

private theorem box12271_13_gram23_run : box12271_13_gram22_left.bind (run row12271Orientation.signs 27 0xa194a980a183a083a06363b291b290b290b1a94121306320321032b8a8b7a3b782b5a19487b3a0b3a18391b290b292b181b021b0b130) = box12271_13_gram23_run0 :=
  box12271_13_gram23_run0_eq

def box12271_13_gram23 : Tree 12 := .close 27 0xa194a980a183a083a06363b291b290b290b1a94121306320321032b8a8b7a3b782b5a19487b3a0b3a18391b290b292b181b021b0b130
private theorem box12271_13_gram23_checked : box12271_13_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram23_run (by decide +kernel)

private def box12271_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram22_right.bind (run row12271Orientation.signs 17 0xa194a983a1838163815393b263b291b2513292b186b032b061b051b0b13061306320))).map Grid.toRows)
private def box12271_13_gram24_run0 : Option (Grid 12) := box12271_13_gram24_run0Rows.map Grid.ofRows
private theorem box12271_13_gram24_run0_eq : (box12271_13_gram22_right.bind (run row12271Orientation.signs 17 0xa194a983a1838163815393b263b291b2513292b186b032b061b051b0b13061306320)) = box12271_13_gram24_run0 := by decide +kernel

private theorem box12271_13_gram24_run : box12271_13_gram22_right.bind (run row12271Orientation.signs 17 0xa194a983a1838163815393b263b291b2513292b186b032b061b051b0b13061306320) = box12271_13_gram24_run0 :=
  box12271_13_gram24_run0_eq

def box12271_13_gram24 : Tree 12 := .close 17 0xa194a983a1838163815393b263b291b2513292b186b032b061b051b0b13061306320
private theorem box12271_13_gram24_checked : box12271_13_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram24_run (by decide +kernel)

def box12271_13_gram22 : Tree 12 := .split 33 0x92b660b2b1323210b28582b02130321032b882b5b28582b02130321032b882b5b28582b0213032b882b5b28582b082b5b28582b082b5b28582b0b25050b882b5b250 3 11 (-151660403630704) box12271_13_gram23 box12271_13_gram24
private theorem box12271_13_gram22_checked : box12271_13_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram22_run box12271_13_gram22_left_eq box12271_13_gram22_right_eq box12271_13_gram23_checked box12271_13_gram24_checked

def box12271_13_gram20 : Tree 12 := .split 9 0xb1838173875353b8a3b793b763b787b3a0b3 0 11 (-3960955898238) box12271_13_gram21 box12271_13_gram22
private theorem box12271_13_gram20_checked : box12271_13_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram20_run box12271_13_gram20_left_eq box12271_13_gram20_right_eq box12271_13_gram21_checked box12271_13_gram22_checked

def box12271_13_gram16 : Tree 12 := .split 2 0x50b250b8 3 11 (-170760264365660) box12271_13_gram17 box12271_13_gram20
private theorem box12271_13_gram16_checked : box12271_13_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram16_run box12271_13_gram16_left_eq box12271_13_gram16_right_eq box12271_13_gram17_checked box12271_13_gram20_checked

def box12271_13_gram10 : Tree 12 := .split 0 0x0 0 11 (-27618838313106) box12271_13_gram11 box12271_13_gram16
private theorem box12271_13_gram10_checked : box12271_13_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram10_run box12271_13_gram10_left_eq box12271_13_gram10_right_eq box12271_13_gram11_checked box12271_13_gram16_checked

private def box12271_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram9_right.bind (run row12271Orientation.signs 8 0x60b3607370b887b353b8b38663b863b7))).map Grid.toRows)
private def box12271_13_gram25_run0 : Option (Grid 12) := box12271_13_gram25_run0Rows.map Grid.ofRows
private theorem box12271_13_gram25_run0_eq : (box12271_13_gram9_right.bind (run row12271Orientation.signs 8 0x60b3607370b887b353b8b38663b863b7)) = box12271_13_gram25_run0 := by decide +kernel

private theorem box12271_13_gram25_run : box12271_13_gram9_right.bind (run row12271Orientation.signs 8 0x60b3607370b887b353b8b38663b863b7) = box12271_13_gram25_run0 :=
  box12271_13_gram25_run0_eq

private def box12271_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram25_run0 0 0 0 11 (-27618838313106) false).map Grid.toRows)
private def box12271_13_gram25_left : Option (Grid 12) := box12271_13_gram25_leftRows.map Grid.ofRows
private theorem box12271_13_gram25_left_eq : splitChild? row12271Orientation.signs box12271_13_gram25_run0 0 0 0 11 (-27618838313106) false = box12271_13_gram25_left := by decide +kernel

private def box12271_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_13_gram25_run0 0 0 0 11 (-27618838313106) true).map Grid.toRows)
private def box12271_13_gram25_right : Option (Grid 12) := box12271_13_gram25_rightRows.map Grid.ofRows
private theorem box12271_13_gram25_right_eq : splitChild? row12271Orientation.signs box12271_13_gram25_run0 0 0 0 11 (-27618838313106) true = box12271_13_gram25_right := by decide +kernel

private def box12271_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram25_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0))).map Grid.toRows)
private def box12271_13_gram26_run0 : Option (Grid 12) := box12271_13_gram26_run0Rows.map Grid.ofRows
private theorem box12271_13_gram26_run0_eq : (box12271_13_gram25_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0)) = box12271_13_gram26_run0 := by decide +kernel

private theorem box12271_13_gram26_run : box12271_13_gram25_left.bind (run row12271Orientation.signs 5 0x605250b865b360b363b0) = box12271_13_gram26_run0 :=
  box12271_13_gram26_run0_eq

def box12271_13_gram26 : Tree 12 := .close 5 0x605250b865b360b363b0
private theorem box12271_13_gram26_checked : box12271_13_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12271_13_gram26_run (by decide +kernel)

private def box12271_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_13_gram25_right.bind (run row12271Orientation.signs 12 0xb063605265b063b0b360b0635062605250b865b360b363b0))).map Grid.toRows)
private def box12271_13_gram27_run0 : Option (Grid 12) := box12271_13_gram27_run0Rows.map Grid.ofRows
private theorem box12271_13_gram27_run0_eq : (box12271_13_gram25_right.bind (run row12271Orientation.signs 12 0xb063605265b063b0b360b0635062605250b865b360b363b0)) = box12271_13_gram27_run0 := by decide +kernel

private theorem box12271_13_gram27_run : box12271_13_gram25_right.bind (run row12271Orientation.signs 12 0xb063605265b063b0b360b0635062605250b865b360b363b0) = box12271_13_gram27_run0 :=
  box12271_13_gram27_run0_eq

def box12271_13_gram27 : Tree 12 := .close 12 0xb063605265b063b0b360b0635062605250b865b360b363b0
private theorem box12271_13_gram27_checked : box12271_13_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12271_13_gram27_run (by decide +kernel)

def box12271_13_gram25 : Tree 12 := .split 8 0x60b3607370b887b353b8b38663b863b7 0 11 (-27618838313106) box12271_13_gram26 box12271_13_gram27
private theorem box12271_13_gram25_checked : box12271_13_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram25_run box12271_13_gram25_left_eq box12271_13_gram25_right_eq box12271_13_gram26_checked box12271_13_gram27_checked

def box12271_13_gram9 : Tree 12 := .split 0 0x0 3 11 (-132560542895747) box12271_13_gram10 box12271_13_gram25
private theorem box12271_13_gram9_checked : box12271_13_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_13_gram9_run box12271_13_gram9_left_eq box12271_13_gram9_right_eq box12271_13_gram10_checked box12271_13_gram25_checked

def box12271_13_gram1 : Tree 12 := .split 0 0x0 0 11 (-74934603142841) box12271_13_gram2 box12271_13_gram9
theorem box12271_13_gram1_checked : box12271_13_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_13_gram1_run box12271_13_gram1_left_eq box12271_13_gram1_right_eq box12271_13_gram2_checked box12271_13_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
