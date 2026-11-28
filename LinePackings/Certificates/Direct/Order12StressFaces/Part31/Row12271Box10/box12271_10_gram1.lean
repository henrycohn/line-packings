module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box10.Bounds

/-! # Gram checks for row 12271 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12271_10_gram1_run : box12271_10_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram0_left

private def box12271_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram0_left 0 0 0 11 (-78153712805233) false).map Grid.toRows)
private def box12271_10_gram1_left : Option (Grid 12) := box12271_10_gram1_leftRows.map Grid.ofRows
private theorem box12271_10_gram1_left_eq : splitChild? row12271Orientation.signs box12271_10_gram0_left 0 0 0 11 (-78153712805233) false = box12271_10_gram1_left := by decide +kernel

private def box12271_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram0_left 0 0 0 11 (-78153712805233) true).map Grid.toRows)
private def box12271_10_gram1_right : Option (Grid 12) := box12271_10_gram1_rightRows.map Grid.ofRows
private theorem box12271_10_gram1_right_eq : splitChild? row12271Orientation.signs box12271_10_gram0_left 0 0 0 11 (-78153712805233) true = box12271_10_gram1_right := by decide +kernel

private theorem box12271_10_gram2_run : box12271_10_gram1_left.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram1_left :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram1_left

private def box12271_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram1_left 0 0 3 11 (-141046103706246) false).map Grid.toRows)
private def box12271_10_gram2_left : Option (Grid 12) := box12271_10_gram2_leftRows.map Grid.ofRows
private theorem box12271_10_gram2_left_eq : splitChild? row12271Orientation.signs box12271_10_gram1_left 0 0 3 11 (-141046103706246) false = box12271_10_gram2_left := by decide +kernel

private def box12271_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram1_left 0 0 3 11 (-141046103706246) true).map Grid.toRows)
private def box12271_10_gram2_right : Option (Grid 12) := box12271_10_gram2_rightRows.map Grid.ofRows
private theorem box12271_10_gram2_right_eq : splitChild? row12271Orientation.signs box12271_10_gram1_left 0 0 3 11 (-141046103706246) true = box12271_10_gram2_right := by decide +kernel

private def box12271_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073))).map Grid.toRows)
private def box12271_10_gram3_run0 : Option (Grid 12) := box12271_10_gram3_run0Rows.map Grid.ofRows
private theorem box12271_10_gram3_run0_eq : (box12271_10_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073)) = box12271_10_gram3_run0 := by decide +kernel

private theorem box12271_10_gram3_run : box12271_10_gram2_left.bind (run row12271Orientation.signs 2 0xb183b073) = box12271_10_gram3_run0 :=
  box12271_10_gram3_run0_eq

private def box12271_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram3_run0 0 0 0 11 (-125454157637358) false).map Grid.toRows)
private def box12271_10_gram3_left : Option (Grid 12) := box12271_10_gram3_leftRows.map Grid.ofRows
private theorem box12271_10_gram3_left_eq : splitChild? row12271Orientation.signs box12271_10_gram3_run0 0 0 0 11 (-125454157637358) false = box12271_10_gram3_left := by decide +kernel

private def box12271_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram3_run0 0 0 0 11 (-125454157637358) true).map Grid.toRows)
private def box12271_10_gram3_right : Option (Grid 12) := box12271_10_gram3_rightRows.map Grid.ofRows
private theorem box12271_10_gram3_right_eq : splitChild? row12271Orientation.signs box12271_10_gram3_run0 0 0 0 11 (-125454157637358) true = box12271_10_gram3_right := by decide +kernel

private def box12271_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram3_left.bind (run row12271Orientation.signs 8 0xb073705350b2b210b07370b2b130b120))).map Grid.toRows)
private def box12271_10_gram4_run0 : Option (Grid 12) := box12271_10_gram4_run0Rows.map Grid.ofRows
private theorem box12271_10_gram4_run0_eq : (box12271_10_gram3_left.bind (run row12271Orientation.signs 8 0xb073705350b2b210b07370b2b130b120)) = box12271_10_gram4_run0 := by decide +kernel

private theorem box12271_10_gram4_run : box12271_10_gram3_left.bind (run row12271Orientation.signs 8 0xb073705350b2b210b07370b2b130b120) = box12271_10_gram4_run0 :=
  box12271_10_gram4_run0_eq

def box12271_10_gram4 : Tree 12 := .close 8 0xb073705350b2b210b07370b2b130b120
private theorem box12271_10_gram4_checked : box12271_10_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram4_run (by decide +kernel)

private theorem box12271_10_gram5_run : box12271_10_gram3_right.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram3_right :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram3_right

private def box12271_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram3_right 0 0 3 11 (-174448890910510) false).map Grid.toRows)
private def box12271_10_gram5_left : Option (Grid 12) := box12271_10_gram5_leftRows.map Grid.ofRows
private theorem box12271_10_gram5_left_eq : splitChild? row12271Orientation.signs box12271_10_gram3_right 0 0 3 11 (-174448890910510) false = box12271_10_gram5_left := by decide +kernel

private def box12271_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram3_right 0 0 3 11 (-174448890910510) true).map Grid.toRows)
private def box12271_10_gram5_right : Option (Grid 12) := box12271_10_gram5_rightRows.map Grid.ofRows
private theorem box12271_10_gram5_right_eq : splitChild? row12271Orientation.signs box12271_10_gram3_right 0 0 3 11 (-174448890910510) true = box12271_10_gram5_right := by decide +kernel

private def box12271_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram5_left.bind (run row12271Orientation.signs 8 0x73b070b3b07370b87083875353b887b3))).map Grid.toRows)
private def box12271_10_gram6_run0 : Option (Grid 12) := box12271_10_gram6_run0Rows.map Grid.ofRows
private theorem box12271_10_gram6_run0_eq : (box12271_10_gram5_left.bind (run row12271Orientation.signs 8 0x73b070b3b07370b87083875353b887b3)) = box12271_10_gram6_run0 := by decide +kernel

private theorem box12271_10_gram6_run : box12271_10_gram5_left.bind (run row12271Orientation.signs 8 0x73b070b3b07370b87083875353b887b3) = box12271_10_gram6_run0 :=
  box12271_10_gram6_run0_eq

def box12271_10_gram6 : Tree 12 := .close 8 0x73b070b3b07370b87083875353b887b3
private theorem box12271_10_gram6_checked : box12271_10_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram6_run (by decide +kernel)

private def box12271_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram5_right.bind (run row12271Orientation.signs 5 0xb07370b8875353b887b3))).map Grid.toRows)
private def box12271_10_gram7_run0 : Option (Grid 12) := box12271_10_gram7_run0Rows.map Grid.ofRows
private theorem box12271_10_gram7_run0_eq : (box12271_10_gram5_right.bind (run row12271Orientation.signs 5 0xb07370b8875353b887b3)) = box12271_10_gram7_run0 := by decide +kernel

private theorem box12271_10_gram7_run : box12271_10_gram5_right.bind (run row12271Orientation.signs 5 0xb07370b8875353b887b3) = box12271_10_gram7_run0 :=
  box12271_10_gram7_run0_eq

def box12271_10_gram7 : Tree 12 := .close 5 0xb07370b8875353b887b3
private theorem box12271_10_gram7_checked : box12271_10_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram7_run (by decide +kernel)

def box12271_10_gram5 : Tree 12 := .split 0 0x0 3 11 (-174448890910510) box12271_10_gram6 box12271_10_gram7
private theorem box12271_10_gram5_checked : box12271_10_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram5_run box12271_10_gram5_left_eq box12271_10_gram5_right_eq box12271_10_gram6_checked box12271_10_gram7_checked

def box12271_10_gram3 : Tree 12 := .split 2 0xb183b073 0 11 (-125454157637358) box12271_10_gram4 box12271_10_gram5
private theorem box12271_10_gram3_checked : box12271_10_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram3_run box12271_10_gram3_left_eq box12271_10_gram3_right_eq box12271_10_gram4_checked box12271_10_gram5_checked

private def box12271_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram2_right.bind (run row12271Orientation.signs 16 0xb0737062b36060b372536032b320321053b821b0b380b13063b863b7b083b173))).map Grid.toRows)
private def box12271_10_gram8_run0 : Option (Grid 12) := box12271_10_gram8_run0Rows.map Grid.ofRows
private theorem box12271_10_gram8_run0_eq : (box12271_10_gram2_right.bind (run row12271Orientation.signs 16 0xb0737062b36060b372536032b320321053b821b0b380b13063b863b7b083b173)) = box12271_10_gram8_run0 := by decide +kernel

private theorem box12271_10_gram8_run : box12271_10_gram2_right.bind (run row12271Orientation.signs 16 0xb0737062b36060b372536032b320321053b821b0b380b13063b863b7b083b173) = box12271_10_gram8_run0 :=
  box12271_10_gram8_run0_eq

def box12271_10_gram8 : Tree 12 := .close 16 0xb0737062b36060b372536032b320321053b821b0b380b13063b863b7b083b173
private theorem box12271_10_gram8_checked : box12271_10_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram8_run (by decide +kernel)

def box12271_10_gram2 : Tree 12 := .split 0 0x0 3 11 (-141046103706246) box12271_10_gram3 box12271_10_gram8
private theorem box12271_10_gram2_checked : box12271_10_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram2_run box12271_10_gram2_left_eq box12271_10_gram2_right_eq box12271_10_gram3_checked box12271_10_gram8_checked

private theorem box12271_10_gram9_run : box12271_10_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_10_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_10_gram1_right

private def box12271_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram1_right 0 0 3 11 (-130641247215583) false).map Grid.toRows)
private def box12271_10_gram9_left : Option (Grid 12) := box12271_10_gram9_leftRows.map Grid.ofRows
private theorem box12271_10_gram9_left_eq : splitChild? row12271Orientation.signs box12271_10_gram1_right 0 0 3 11 (-130641247215583) false = box12271_10_gram9_left := by decide +kernel

private def box12271_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram1_right 0 0 3 11 (-130641247215583) true).map Grid.toRows)
private def box12271_10_gram9_right : Option (Grid 12) := box12271_10_gram9_rightRows.map Grid.ofRows
private theorem box12271_10_gram9_right_eq : splitChild? row12271Orientation.signs box12271_10_gram1_right 0 0 3 11 (-130641247215583) true = box12271_10_gram9_right := by decide +kernel

private def box12271_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram9_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_10_gram10_run0 : Option (Grid 12) := box12271_10_gram10_run0Rows.map Grid.ofRows
private theorem box12271_10_gram10_run0_eq : (box12271_10_gram9_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_10_gram10_run0 := by decide +kernel

private theorem box12271_10_gram10_run : box12271_10_gram9_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_10_gram10_run0 :=
  box12271_10_gram10_run0_eq

private def box12271_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram10_run0 0 0 0 11 (-30486147651899) false).map Grid.toRows)
private def box12271_10_gram10_left : Option (Grid 12) := box12271_10_gram10_leftRows.map Grid.ofRows
private theorem box12271_10_gram10_left_eq : splitChild? row12271Orientation.signs box12271_10_gram10_run0 0 0 0 11 (-30486147651899) false = box12271_10_gram10_left := by decide +kernel

private def box12271_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram10_run0 0 0 0 11 (-30486147651899) true).map Grid.toRows)
private def box12271_10_gram10_right : Option (Grid 12) := box12271_10_gram10_rightRows.map Grid.ofRows
private theorem box12271_10_gram10_right_eq : splitChild? row12271Orientation.signs box12271_10_gram10_run0 0 0 0 11 (-30486147651899) true = box12271_10_gram10_right := by decide +kernel

private def box12271_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8))).map Grid.toRows)
private def box12271_10_gram11_run0 : Option (Grid 12) := box12271_10_gram11_run0Rows.map Grid.ofRows
private theorem box12271_10_gram11_run0_eq : (box12271_10_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8)) = box12271_10_gram11_run0 := by decide +kernel

private theorem box12271_10_gram11_run : box12271_10_gram10_left.bind (run row12271Orientation.signs 2 0x50b270b8) = box12271_10_gram11_run0 :=
  box12271_10_gram11_run0_eq

private def box12271_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram11_run0 0 0 3 11 (-169246462665179) false).map Grid.toRows)
private def box12271_10_gram11_left : Option (Grid 12) := box12271_10_gram11_leftRows.map Grid.ofRows
private theorem box12271_10_gram11_left_eq : splitChild? row12271Orientation.signs box12271_10_gram11_run0 0 0 3 11 (-169246462665179) false = box12271_10_gram11_left := by decide +kernel

private def box12271_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram11_run0 0 0 3 11 (-169246462665179) true).map Grid.toRows)
private def box12271_10_gram11_right : Option (Grid 12) := box12271_10_gram11_rightRows.map Grid.ofRows
private theorem box12271_10_gram11_right_eq : splitChild? row12271Orientation.signs box12271_10_gram11_run0 0 0 3 11 (-169246462665179) true = box12271_10_gram11_right := by decide +kernel

private def box12271_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram11_left.bind (run row12271Orientation.signs 11 0x50b2b2505073a04170b8b1838173875353b8a3b787b3))).map Grid.toRows)
private def box12271_10_gram12_run0 : Option (Grid 12) := box12271_10_gram12_run0Rows.map Grid.ofRows
private theorem box12271_10_gram12_run0_eq : (box12271_10_gram11_left.bind (run row12271Orientation.signs 11 0x50b2b2505073a04170b8b1838173875353b8a3b787b3)) = box12271_10_gram12_run0 := by decide +kernel

private theorem box12271_10_gram12_run : box12271_10_gram11_left.bind (run row12271Orientation.signs 11 0x50b2b2505073a04170b8b1838173875353b8a3b787b3) = box12271_10_gram12_run0 :=
  box12271_10_gram12_run0_eq

private def box12271_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram12_run0 0 0 0 11 (-54319930228566) false).map Grid.toRows)
private def box12271_10_gram12_left : Option (Grid 12) := box12271_10_gram12_leftRows.map Grid.ofRows
private theorem box12271_10_gram12_left_eq : splitChild? row12271Orientation.signs box12271_10_gram12_run0 0 0 0 11 (-54319930228566) false = box12271_10_gram12_left := by decide +kernel

private def box12271_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram12_run0 0 0 0 11 (-54319930228566) true).map Grid.toRows)
private def box12271_10_gram12_right : Option (Grid 12) := box12271_10_gram12_rightRows.map Grid.ofRows
private theorem box12271_10_gram12_right_eq : splitChild? row12271Orientation.signs box12271_10_gram12_run0 0 0 0 11 (-54319930228566) true = box12271_10_gram12_right := by decide +kernel

private def box12271_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram12_left.bind (run row12271Orientation.signs 23 0x20b882b5b28580a3a073705350b282b0b25082b580a3a073705350b2b052b250a08770b3507350b270b1b250b130))).map Grid.toRows)
private def box12271_10_gram13_run0 : Option (Grid 12) := box12271_10_gram13_run0Rows.map Grid.ofRows
private theorem box12271_10_gram13_run0_eq : (box12271_10_gram12_left.bind (run row12271Orientation.signs 23 0x20b882b5b28580a3a073705350b282b0b25082b580a3a073705350b2b052b250a08770b3507350b270b1b250b130)) = box12271_10_gram13_run0 := by decide +kernel

private theorem box12271_10_gram13_run : box12271_10_gram12_left.bind (run row12271Orientation.signs 23 0x20b882b5b28580a3a073705350b282b0b25082b580a3a073705350b2b052b250a08770b3507350b270b1b250b130) = box12271_10_gram13_run0 :=
  box12271_10_gram13_run0_eq

def box12271_10_gram13 : Tree 12 := .close 23 0x20b882b5b28580a3a073705350b282b0b25082b580a3a073705350b2b052b250a08770b3507350b270b1b250b130
private theorem box12271_10_gram13_checked : box12271_10_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram13_run (by decide +kernel)

private def box12271_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram12_right.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b28582b0b280213032b882b5b28582b082b5b28582b0b250b130))).map Grid.toRows)
private def box12271_10_gram14_run0 : Option (Grid 12) := box12271_10_gram14_run0Rows.map Grid.ofRows
private theorem box12271_10_gram14_run0_eq : (box12271_10_gram12_right.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b28582b0b280213032b882b5b28582b082b5b28582b0b250b130)) = box12271_10_gram14_run0 := by decide +kernel

private theorem box12271_10_gram14_run : box12271_10_gram12_right.bind (run row12271Orientation.signs 18 0x321021b932b892b682b5b28582b0b280213032b882b5b28582b082b5b28582b0b250b130) = box12271_10_gram14_run0 :=
  box12271_10_gram14_run0_eq

def box12271_10_gram14 : Tree 12 := .close 18 0x321021b932b892b682b5b28582b0b280213032b882b5b28582b082b5b28582b0b250b130
private theorem box12271_10_gram14_checked : box12271_10_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram14_run (by decide +kernel)

def box12271_10_gram12 : Tree 12 := .split 11 0x50b2b2505073a04170b8b1838173875353b8a3b787b3 0 11 (-54319930228566) box12271_10_gram13 box12271_10_gram14
private theorem box12271_10_gram12_checked : box12271_10_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram12_run box12271_10_gram12_left_eq box12271_10_gram12_right_eq box12271_10_gram13_checked box12271_10_gram14_checked

private def box12271_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram11_right.bind (run row12271Orientation.signs 29 0xb230b320321032b882b5b285b05282b021b0b250b1302130321082b5b073807350738753705350b221b0b250b13053b870b850b887b3b183b073))).map Grid.toRows)
private def box12271_10_gram15_run0 : Option (Grid 12) := box12271_10_gram15_run0Rows.map Grid.ofRows
private theorem box12271_10_gram15_run0_eq : (box12271_10_gram11_right.bind (run row12271Orientation.signs 29 0xb230b320321032b882b5b285b05282b021b0b250b1302130321082b5b073807350738753705350b221b0b250b13053b870b850b887b3b183b073)) = box12271_10_gram15_run0 := by decide +kernel

private theorem box12271_10_gram15_run : box12271_10_gram11_right.bind (run row12271Orientation.signs 29 0xb230b320321032b882b5b285b05282b021b0b250b1302130321082b5b073807350738753705350b221b0b250b13053b870b850b887b3b183b073) = box12271_10_gram15_run0 :=
  box12271_10_gram15_run0_eq

def box12271_10_gram15 : Tree 12 := .close 29 0xb230b320321032b882b5b285b05282b021b0b250b1302130321082b5b073807350738753705350b221b0b250b13053b870b850b887b3b183b073
private theorem box12271_10_gram15_checked : box12271_10_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram15_run (by decide +kernel)

def box12271_10_gram11 : Tree 12 := .split 2 0x50b270b8 3 11 (-169246462665179) box12271_10_gram12 box12271_10_gram15
private theorem box12271_10_gram11_checked : box12271_10_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram11_run box12271_10_gram11_left_eq box12271_10_gram11_right_eq box12271_10_gram12_checked box12271_10_gram15_checked

private def box12271_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8))).map Grid.toRows)
private def box12271_10_gram16_run0 : Option (Grid 12) := box12271_10_gram16_run0Rows.map Grid.ofRows
private theorem box12271_10_gram16_run0_eq : (box12271_10_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8)) = box12271_10_gram16_run0 := by decide +kernel

private theorem box12271_10_gram16_run : box12271_10_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8) = box12271_10_gram16_run0 :=
  box12271_10_gram16_run0_eq

private def box12271_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram16_run0 0 0 3 11 (-169246462665179) false).map Grid.toRows)
private def box12271_10_gram16_left : Option (Grid 12) := box12271_10_gram16_leftRows.map Grid.ofRows
private theorem box12271_10_gram16_left_eq : splitChild? row12271Orientation.signs box12271_10_gram16_run0 0 0 3 11 (-169246462665179) false = box12271_10_gram16_left := by decide +kernel

private def box12271_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram16_run0 0 0 3 11 (-169246462665179) true).map Grid.toRows)
private def box12271_10_gram16_right : Option (Grid 12) := box12271_10_gram16_rightRows.map Grid.ofRows
private theorem box12271_10_gram16_right_eq : splitChild? row12271Orientation.signs box12271_10_gram16_run0 0 0 3 11 (-169246462665179) true = box12271_10_gram16_right := by decide +kernel

private def box12271_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram16_left.bind (run row12271Orientation.signs 3 0xb183817387b3))).map Grid.toRows)
private def box12271_10_gram17_run0 : Option (Grid 12) := box12271_10_gram17_run0Rows.map Grid.ofRows
private theorem box12271_10_gram17_run0_eq : (box12271_10_gram16_left.bind (run row12271Orientation.signs 3 0xb183817387b3)) = box12271_10_gram17_run0 := by decide +kernel

private theorem box12271_10_gram17_run : box12271_10_gram16_left.bind (run row12271Orientation.signs 3 0xb183817387b3) = box12271_10_gram17_run0 :=
  box12271_10_gram17_run0_eq

private def box12271_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram17_run0 0 0 0 11 (-6652365075232) false).map Grid.toRows)
private def box12271_10_gram17_left : Option (Grid 12) := box12271_10_gram17_leftRows.map Grid.ofRows
private theorem box12271_10_gram17_left_eq : splitChild? row12271Orientation.signs box12271_10_gram17_run0 0 0 0 11 (-6652365075232) false = box12271_10_gram17_left := by decide +kernel

private def box12271_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram17_run0 0 0 0 11 (-6652365075232) true).map Grid.toRows)
private def box12271_10_gram17_right : Option (Grid 12) := box12271_10_gram17_rightRows.map Grid.ofRows
private theorem box12271_10_gram17_right_eq : splitChild? row12271Orientation.signs box12271_10_gram17_run0 0 0 0 11 (-6652365075232) true = box12271_10_gram17_right := by decide +kernel

private def box12271_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram17_left.bind (run row12271Orientation.signs 29 0xb9212130b120321021b932b892b682b5b285b18391b281b292b182b02130321032b892b682b5b28582b021b082b5b285b18382b081b0b250b130))).map Grid.toRows)
private def box12271_10_gram18_run0 : Option (Grid 12) := box12271_10_gram18_run0Rows.map Grid.ofRows
private theorem box12271_10_gram18_run0_eq : (box12271_10_gram17_left.bind (run row12271Orientation.signs 29 0xb9212130b120321021b932b892b682b5b285b18391b281b292b182b02130321032b892b682b5b28582b021b082b5b285b18382b081b0b250b130)) = box12271_10_gram18_run0 := by decide +kernel

private theorem box12271_10_gram18_run : box12271_10_gram17_left.bind (run row12271Orientation.signs 29 0xb9212130b120321021b932b892b682b5b285b18391b281b292b182b02130321032b892b682b5b28582b021b082b5b285b18382b081b0b250b130) = box12271_10_gram18_run0 :=
  box12271_10_gram18_run0_eq

def box12271_10_gram18 : Tree 12 := .close 29 0xb9212130b120321021b932b892b682b5b285b18391b281b292b182b02130321032b892b682b5b28582b021b082b5b285b18382b081b0b250b130
private theorem box12271_10_gram18_checked : box12271_10_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram18_run (by decide +kernel)

private def box12271_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram17_right.bind (run row12271Orientation.signs 24 0xb980b960809690b260b290b1903186b0b120b28591b260b282b021b0b12092b682b5b28582b082b5b28582b0b250b130))).map Grid.toRows)
private def box12271_10_gram19_run0 : Option (Grid 12) := box12271_10_gram19_run0Rows.map Grid.ofRows
private theorem box12271_10_gram19_run0_eq : (box12271_10_gram17_right.bind (run row12271Orientation.signs 24 0xb980b960809690b260b290b1903186b0b120b28591b260b282b021b0b12092b682b5b28582b082b5b28582b0b250b130)) = box12271_10_gram19_run0 := by decide +kernel

private theorem box12271_10_gram19_run : box12271_10_gram17_right.bind (run row12271Orientation.signs 24 0xb980b960809690b260b290b1903186b0b120b28591b260b282b021b0b12092b682b5b28582b082b5b28582b0b250b130) = box12271_10_gram19_run0 :=
  box12271_10_gram19_run0_eq

def box12271_10_gram19 : Tree 12 := .close 24 0xb980b960809690b260b290b1903186b0b120b28591b260b282b021b0b12092b682b5b28582b082b5b28582b0b250b130
private theorem box12271_10_gram19_checked : box12271_10_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram19_run (by decide +kernel)

def box12271_10_gram17 : Tree 12 := .split 3 0xb183817387b3 0 11 (-6652365075232) box12271_10_gram18 box12271_10_gram19
private theorem box12271_10_gram17_checked : box12271_10_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram17_run box12271_10_gram17_left_eq box12271_10_gram17_right_eq box12271_10_gram18_checked box12271_10_gram19_checked

private def box12271_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram16_right.bind (run row12271Orientation.signs 2 0xa3b7b183))).map Grid.toRows)
private def box12271_10_gram20_run0 : Option (Grid 12) := box12271_10_gram20_run0Rows.map Grid.ofRows
private theorem box12271_10_gram20_run0_eq : (box12271_10_gram16_right.bind (run row12271Orientation.signs 2 0xa3b7b183)) = box12271_10_gram20_run0 := by decide +kernel

private theorem box12271_10_gram20_run : box12271_10_gram16_right.bind (run row12271Orientation.signs 2 0xa3b7b183) = box12271_10_gram20_run0 :=
  box12271_10_gram20_run0_eq

private def box12271_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram20_run0 0 0 0 11 (-6652365075232) false).map Grid.toRows)
private def box12271_10_gram20_left : Option (Grid 12) := box12271_10_gram20_leftRows.map Grid.ofRows
private theorem box12271_10_gram20_left_eq : splitChild? row12271Orientation.signs box12271_10_gram20_run0 0 0 0 11 (-6652365075232) false = box12271_10_gram20_left := by decide +kernel

private def box12271_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram20_run0 0 0 0 11 (-6652365075232) true).map Grid.toRows)
private def box12271_10_gram20_right : Option (Grid 12) := box12271_10_gram20_rightRows.map Grid.ofRows
private theorem box12271_10_gram20_right_eq : splitChild? row12271Orientation.signs box12271_10_gram20_run0 0 0 0 11 (-6652365075232) true = box12271_10_gram20_right := by decide +kernel

private def box12271_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram20_left.bind (run row12271Orientation.signs 22 0x91a4a983a18393b291b281b2b13282b032b02130321032b892b682b5b28582b0213032b882b5b28582b0b250))).map Grid.toRows)
private def box12271_10_gram21_run0 : Option (Grid 12) := box12271_10_gram21_run0Rows.map Grid.ofRows
private theorem box12271_10_gram21_run0_eq : (box12271_10_gram20_left.bind (run row12271Orientation.signs 22 0x91a4a983a18393b291b281b2b13282b032b02130321032b892b682b5b28582b0213032b882b5b28582b0b250)) = box12271_10_gram21_run0 := by decide +kernel

private theorem box12271_10_gram21_run : box12271_10_gram20_left.bind (run row12271Orientation.signs 22 0x91a4a983a18393b291b281b2b13282b032b02130321032b892b682b5b28582b0213032b882b5b28582b0b250) = box12271_10_gram21_run0 :=
  box12271_10_gram21_run0_eq

def box12271_10_gram21 : Tree 12 := .close 22 0x91a4a983a18393b291b281b2b13282b032b02130321032b892b682b5b28582b0213032b882b5b28582b0b250
private theorem box12271_10_gram21_checked : box12271_10_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram21_run (by decide +kernel)

private def box12271_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram20_right.bind (run row12271Orientation.signs 32 0x91a4a983a183816393b263b291b261b286b061b02130632032b892b682b5b28560b282b032b0b130b1206120321082b5b28582b0213032b882b5b28582b0b250))).map Grid.toRows)
private def box12271_10_gram22_run0 : Option (Grid 12) := box12271_10_gram22_run0Rows.map Grid.ofRows
private theorem box12271_10_gram22_run0_eq : (box12271_10_gram20_right.bind (run row12271Orientation.signs 32 0x91a4a983a183816393b263b291b261b286b061b02130632032b892b682b5b28560b282b032b0b130b1206120321082b5b28582b0213032b882b5b28582b0b250)) = box12271_10_gram22_run0 := by decide +kernel

private theorem box12271_10_gram22_run : box12271_10_gram20_right.bind (run row12271Orientation.signs 32 0x91a4a983a183816393b263b291b261b286b061b02130632032b892b682b5b28560b282b032b0b130b1206120321082b5b28582b0213032b882b5b28582b0b250) = box12271_10_gram22_run0 :=
  box12271_10_gram22_run0_eq

def box12271_10_gram22 : Tree 12 := .close 32 0x91a4a983a183816393b263b291b261b286b061b02130632032b892b682b5b28560b282b032b0b130b1206120321082b5b28582b0213032b882b5b28582b0b250
private theorem box12271_10_gram22_checked : box12271_10_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram22_run (by decide +kernel)

def box12271_10_gram20 : Tree 12 := .split 2 0xa3b7b183 0 11 (-6652365075232) box12271_10_gram21 box12271_10_gram22
private theorem box12271_10_gram20_checked : box12271_10_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram20_run box12271_10_gram20_left_eq box12271_10_gram20_right_eq box12271_10_gram21_checked box12271_10_gram22_checked

def box12271_10_gram16 : Tree 12 := .split 4 0x82b5b25050b250b8 3 11 (-169246462665179) box12271_10_gram17 box12271_10_gram20
private theorem box12271_10_gram16_checked : box12271_10_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram16_run box12271_10_gram16_left_eq box12271_10_gram16_right_eq box12271_10_gram17_checked box12271_10_gram20_checked

def box12271_10_gram10 : Tree 12 := .split 1 0x8753 0 11 (-30486147651899) box12271_10_gram11 box12271_10_gram16
private theorem box12271_10_gram10_checked : box12271_10_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram10_run box12271_10_gram10_left_eq box12271_10_gram10_right_eq box12271_10_gram11_checked box12271_10_gram16_checked

private def box12271_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram9_right.bind (run row12271Orientation.signs 7 0x60b3b386607363b870b863b787b3))).map Grid.toRows)
private def box12271_10_gram23_run0 : Option (Grid 12) := box12271_10_gram23_run0Rows.map Grid.ofRows
private theorem box12271_10_gram23_run0_eq : (box12271_10_gram9_right.bind (run row12271Orientation.signs 7 0x60b3b386607363b870b863b787b3)) = box12271_10_gram23_run0 := by decide +kernel

private theorem box12271_10_gram23_run : box12271_10_gram9_right.bind (run row12271Orientation.signs 7 0x60b3b386607363b870b863b787b3) = box12271_10_gram23_run0 :=
  box12271_10_gram23_run0_eq

private def box12271_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram23_run0 0 0 0 11 (-30486147651899) false).map Grid.toRows)
private def box12271_10_gram23_left : Option (Grid 12) := box12271_10_gram23_leftRows.map Grid.ofRows
private theorem box12271_10_gram23_left_eq : splitChild? row12271Orientation.signs box12271_10_gram23_run0 0 0 0 11 (-30486147651899) false = box12271_10_gram23_left := by decide +kernel

private def box12271_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_10_gram23_run0 0 0 0 11 (-30486147651899) true).map Grid.toRows)
private def box12271_10_gram23_right : Option (Grid 12) := box12271_10_gram23_rightRows.map Grid.ofRows
private theorem box12271_10_gram23_right_eq : splitChild? row12271Orientation.signs box12271_10_gram23_run0 0 0 0 11 (-30486147651899) true = box12271_10_gram23_right := by decide +kernel

private def box12271_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram23_left.bind (run row12271Orientation.signs 11 0x653232b0b250321053b850b8b37665b3b06350b263b0))).map Grid.toRows)
private def box12271_10_gram24_run0 : Option (Grid 12) := box12271_10_gram24_run0Rows.map Grid.ofRows
private theorem box12271_10_gram24_run0_eq : (box12271_10_gram23_left.bind (run row12271Orientation.signs 11 0x653232b0b250321053b850b8b37665b3b06350b263b0)) = box12271_10_gram24_run0 := by decide +kernel

private theorem box12271_10_gram24_run : box12271_10_gram23_left.bind (run row12271Orientation.signs 11 0x653232b0b250321053b850b8b37665b3b06350b263b0) = box12271_10_gram24_run0 :=
  box12271_10_gram24_run0_eq

def box12271_10_gram24 : Tree 12 := .close 11 0x653232b0b250321053b850b8b37665b3b06350b263b0
private theorem box12271_10_gram24_checked : box12271_10_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box12271_10_gram24_run (by decide +kernel)

private def box12271_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_10_gram23_right.bind (run row12271Orientation.signs 7 0xb085b0635062605250b865b363b0))).map Grid.toRows)
private def box12271_10_gram25_run0 : Option (Grid 12) := box12271_10_gram25_run0Rows.map Grid.ofRows
private theorem box12271_10_gram25_run0_eq : (box12271_10_gram23_right.bind (run row12271Orientation.signs 7 0xb085b0635062605250b865b363b0)) = box12271_10_gram25_run0 := by decide +kernel

private theorem box12271_10_gram25_run : box12271_10_gram23_right.bind (run row12271Orientation.signs 7 0xb085b0635062605250b865b363b0) = box12271_10_gram25_run0 :=
  box12271_10_gram25_run0_eq

def box12271_10_gram25 : Tree 12 := .close 7 0xb085b0635062605250b865b363b0
private theorem box12271_10_gram25_checked : box12271_10_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12271_10_gram25_run (by decide +kernel)

def box12271_10_gram23 : Tree 12 := .split 7 0x60b3b386607363b870b863b787b3 0 11 (-30486147651899) box12271_10_gram24 box12271_10_gram25
private theorem box12271_10_gram23_checked : box12271_10_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram23_run box12271_10_gram23_left_eq box12271_10_gram23_right_eq box12271_10_gram24_checked box12271_10_gram25_checked

def box12271_10_gram9 : Tree 12 := .split 0 0x0 3 11 (-130641247215583) box12271_10_gram10 box12271_10_gram23
private theorem box12271_10_gram9_checked : box12271_10_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_10_gram9_run box12271_10_gram9_left_eq box12271_10_gram9_right_eq box12271_10_gram10_checked box12271_10_gram23_checked

def box12271_10_gram1 : Tree 12 := .split 0 0x0 0 11 (-78153712805233) box12271_10_gram2 box12271_10_gram9
theorem box12271_10_gram1_checked : box12271_10_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_10_gram1_run box12271_10_gram1_left_eq box12271_10_gram1_right_eq box12271_10_gram2_checked box12271_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
