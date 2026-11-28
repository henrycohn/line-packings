module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box04.Bounds

/-! # Gram checks for row 11663 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_4_gram1_run : box11663_4_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram0_left

private def box11663_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_left 0 0 8 11 (-110486211405194) false).map Grid.toRows)
private def box11663_4_gram1_left : Option (Grid 12) := box11663_4_gram1_leftRows.map Grid.ofRows
private theorem box11663_4_gram1_left_eq : splitChild? row11663Orientation.signs box11663_4_gram0_left 0 0 8 11 (-110486211405194) false = box11663_4_gram1_left := by decide +kernel

private def box11663_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_left 0 0 8 11 (-110486211405194) true).map Grid.toRows)
private def box11663_4_gram1_right : Option (Grid 12) := box11663_4_gram1_rightRows.map Grid.ofRows
private theorem box11663_4_gram1_right_eq : splitChild? row11663Orientation.signs box11663_4_gram0_left 0 0 8 11 (-110486211405194) true = box11663_4_gram1_right := by decide +kernel

private def box11663_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380))).map Grid.toRows)
private def box11663_4_gram2_run0 : Option (Grid 12) := box11663_4_gram2_run0Rows.map Grid.ofRows
private theorem box11663_4_gram2_run0_eq : (box11663_4_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380)) = box11663_4_gram2_run0 := by decide +kernel

private theorem box11663_4_gram2_run : box11663_4_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380) = box11663_4_gram2_run0 :=
  box11663_4_gram2_run0_eq

private def box11663_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram2_run0 0 0 0 11 (15903895062786) false).map Grid.toRows)
private def box11663_4_gram2_left : Option (Grid 12) := box11663_4_gram2_leftRows.map Grid.ofRows
private theorem box11663_4_gram2_left_eq : splitChild? row11663Orientation.signs box11663_4_gram2_run0 0 0 0 11 (15903895062786) false = box11663_4_gram2_left := by decide +kernel

private def box11663_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram2_run0 0 0 0 11 (15903895062786) true).map Grid.toRows)
private def box11663_4_gram2_right : Option (Grid 12) := box11663_4_gram2_rightRows.map Grid.ofRows
private theorem box11663_4_gram2_right_eq : splitChild? row11663Orientation.signs box11663_4_gram2_run0 0 0 0 11 (15903895062786) true = box11663_4_gram2_right := by decide +kernel

private def box11663_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130))).map Grid.toRows)
private def box11663_4_gram3_run0 : Option (Grid 12) := box11663_4_gram3_run0Rows.map Grid.ofRows
private theorem box11663_4_gram3_run0_eq : (box11663_4_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130)) = box11663_4_gram3_run0 := by decide +kernel

private theorem box11663_4_gram3_run : box11663_4_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130) = box11663_4_gram3_run0 :=
  box11663_4_gram3_run0_eq

def box11663_4_gram3 : Tree 12 := .close 9 0xb1989183b130813081b380b3b380b830b130
private theorem box11663_4_gram3_checked : box11663_4_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram3_run (by decide +kernel)

private def box11663_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram2_right.bind (run row11663Orientation.signs 2 0x61b3b130))).map Grid.toRows)
private def box11663_4_gram4_run0 : Option (Grid 12) := box11663_4_gram4_run0Rows.map Grid.ofRows
private theorem box11663_4_gram4_run0_eq : (box11663_4_gram2_right.bind (run row11663Orientation.signs 2 0x61b3b130)) = box11663_4_gram4_run0 := by decide +kernel

private theorem box11663_4_gram4_run : box11663_4_gram2_right.bind (run row11663Orientation.signs 2 0x61b3b130) = box11663_4_gram4_run0 :=
  box11663_4_gram4_run0_eq

private def box11663_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram4_run0 0 0 8 11 (-144804682017547) false).map Grid.toRows)
private def box11663_4_gram4_left : Option (Grid 12) := box11663_4_gram4_leftRows.map Grid.ofRows
private theorem box11663_4_gram4_left_eq : splitChild? row11663Orientation.signs box11663_4_gram4_run0 0 0 8 11 (-144804682017547) false = box11663_4_gram4_left := by decide +kernel

private def box11663_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram4_run0 0 0 8 11 (-144804682017547) true).map Grid.toRows)
private def box11663_4_gram4_right : Option (Grid 12) := box11663_4_gram4_rightRows.map Grid.ofRows
private theorem box11663_4_gram4_right_eq : splitChild? row11663Orientation.signs box11663_4_gram4_run0 0 0 8 11 (-144804682017547) true = box11663_4_gram4_right := by decide +kernel

private def box11663_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093ba81b3ba83b380))).map Grid.toRows)
private def box11663_4_gram5_run0 : Option (Grid 12) := box11663_4_gram5_run0Rows.map Grid.ofRows
private theorem box11663_4_gram5_run0_eq : (box11663_4_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093ba81b3ba83b380)) = box11663_4_gram5_run0 := by decide +kernel

private theorem box11663_4_gram5_run : box11663_4_gram4_left.bind (run row11663Orientation.signs 9 0xb19881b39183b830b13093ba81b3ba83b380) = box11663_4_gram5_run0 :=
  box11663_4_gram5_run0_eq

def box11663_4_gram5 : Tree 12 := .close 9 0xb19881b39183b830b13093ba81b3ba83b380
private theorem box11663_4_gram5_checked : box11663_4_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram5_run (by decide +kernel)

private def box11663_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram4_right.bind (run row11663Orientation.signs 27 0xb28681b3904182b032b0b13090b880b6b2869183603282b032b0b3809380b28681b382b0b28682b090b890b6b28682b0b26096b860b8))).map Grid.toRows)
private def box11663_4_gram6_run0 : Option (Grid 12) := box11663_4_gram6_run0Rows.map Grid.ofRows
private theorem box11663_4_gram6_run0_eq : (box11663_4_gram4_right.bind (run row11663Orientation.signs 27 0xb28681b3904182b032b0b13090b880b6b2869183603282b032b0b3809380b28681b382b0b28682b090b890b6b28682b0b26096b860b8)) = box11663_4_gram6_run0 := by decide +kernel

private theorem box11663_4_gram6_run : box11663_4_gram4_right.bind (run row11663Orientation.signs 27 0xb28681b3904182b032b0b13090b880b6b2869183603282b032b0b3809380b28681b382b0b28682b090b890b6b28682b0b26096b860b8) = box11663_4_gram6_run0 :=
  box11663_4_gram6_run0_eq

private def box11663_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram6_run0 0 0 3 11 (48781715836625) false).map Grid.toRows)
private def box11663_4_gram6_left : Option (Grid 12) := box11663_4_gram6_leftRows.map Grid.ofRows
private theorem box11663_4_gram6_left_eq : splitChild? row11663Orientation.signs box11663_4_gram6_run0 0 0 3 11 (48781715836625) false = box11663_4_gram6_left := by decide +kernel

private def box11663_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram6_run0 0 0 3 11 (48781715836625) true).map Grid.toRows)
private def box11663_4_gram6_right : Option (Grid 12) := box11663_4_gram6_rightRows.map Grid.ofRows
private theorem box11663_4_gram6_right_eq : splitChild? row11663Orientation.signs box11663_4_gram6_run0 0 0 3 11 (48781715836625) true = box11663_4_gram6_right := by decide +kernel

private def box11663_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram6_left.bind (run row11663Orientation.signs 12 0xb19891b6613232b081b9b198619881b391839380b1302130))).map Grid.toRows)
private def box11663_4_gram7_run0 : Option (Grid 12) := box11663_4_gram7_run0Rows.map Grid.ofRows
private theorem box11663_4_gram7_run0_eq : (box11663_4_gram6_left.bind (run row11663Orientation.signs 12 0xb19891b6613232b081b9b198619881b391839380b1302130)) = box11663_4_gram7_run0 := by decide +kernel

private theorem box11663_4_gram7_run : box11663_4_gram6_left.bind (run row11663Orientation.signs 12 0xb19891b6613232b081b9b198619881b391839380b1302130) = box11663_4_gram7_run0 :=
  box11663_4_gram7_run0_eq

def box11663_4_gram7 : Tree 12 := .close 12 0xb19891b6613232b081b9b198619881b391839380b1302130
private theorem box11663_4_gram7_checked : box11663_4_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram7_run (by decide +kernel)

private def box11663_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram6_right.bind (run row11663Orientation.signs 15 0x21b992b891b821b8b19892b682b6b28681b39183b26382b09380b8302130))).map Grid.toRows)
private def box11663_4_gram8_run0 : Option (Grid 12) := box11663_4_gram8_run0Rows.map Grid.ofRows
private theorem box11663_4_gram8_run0_eq : (box11663_4_gram6_right.bind (run row11663Orientation.signs 15 0x21b992b891b821b8b19892b682b6b28681b39183b26382b09380b8302130)) = box11663_4_gram8_run0 := by decide +kernel

private theorem box11663_4_gram8_run : box11663_4_gram6_right.bind (run row11663Orientation.signs 15 0x21b992b891b821b8b19892b682b6b28681b39183b26382b09380b8302130) = box11663_4_gram8_run0 :=
  box11663_4_gram8_run0_eq

def box11663_4_gram8 : Tree 12 := .close 15 0x21b992b891b821b8b19892b682b6b28681b39183b26382b09380b8302130
private theorem box11663_4_gram8_checked : box11663_4_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram8_run (by decide +kernel)

def box11663_4_gram6 : Tree 12 := .split 27 0xb28681b3904182b032b0b13090b880b6b2869183603282b032b0b3809380b28681b382b0b28682b090b890b6b28682b0b26096b860b8 3 11 (48781715836625) box11663_4_gram7 box11663_4_gram8
private theorem box11663_4_gram6_checked : box11663_4_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram6_run box11663_4_gram6_left_eq box11663_4_gram6_right_eq box11663_4_gram7_checked box11663_4_gram8_checked

def box11663_4_gram4 : Tree 12 := .split 2 0x61b3b130 8 11 (-144804682017547) box11663_4_gram5 box11663_4_gram6
private theorem box11663_4_gram4_checked : box11663_4_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram4_run box11663_4_gram4_left_eq box11663_4_gram4_right_eq box11663_4_gram5_checked box11663_4_gram6_checked

def box11663_4_gram2 : Tree 12 := .split 2 0xb083b380 0 11 (15903895062786) box11663_4_gram3 box11663_4_gram4
private theorem box11663_4_gram2_checked : box11663_4_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram2_run box11663_4_gram2_left_eq box11663_4_gram2_right_eq box11663_4_gram3_checked box11663_4_gram4_checked

private theorem box11663_4_gram9_run : box11663_4_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram1_right

private def box11663_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram1_right 0 0 0 11 (-22207506387293) false).map Grid.toRows)
private def box11663_4_gram9_left : Option (Grid 12) := box11663_4_gram9_leftRows.map Grid.ofRows
private theorem box11663_4_gram9_left_eq : splitChild? row11663Orientation.signs box11663_4_gram1_right 0 0 0 11 (-22207506387293) false = box11663_4_gram9_left := by decide +kernel

private def box11663_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram1_right 0 0 0 11 (-22207506387293) true).map Grid.toRows)
private def box11663_4_gram9_right : Option (Grid 12) := box11663_4_gram9_rightRows.map Grid.ofRows
private theorem box11663_4_gram9_right_eq : splitChild? row11663Orientation.signs box11663_4_gram1_right 0 0 0 11 (-22207506387293) true = box11663_4_gram9_right := by decide +kernel

private def box11663_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram9_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_4_gram10_run0 : Option (Grid 12) := box11663_4_gram10_run0Rows.map Grid.ofRows
private theorem box11663_4_gram10_run0_eq : (box11663_4_gram9_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_4_gram10_run0 := by decide +kernel

private theorem box11663_4_gram10_run : box11663_4_gram9_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_4_gram10_run0 :=
  box11663_4_gram10_run0_eq

private def box11663_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram10_run0 0 0 8 11 (-68107448517564) false).map Grid.toRows)
private def box11663_4_gram10_left : Option (Grid 12) := box11663_4_gram10_leftRows.map Grid.ofRows
private theorem box11663_4_gram10_left_eq : splitChild? row11663Orientation.signs box11663_4_gram10_run0 0 0 8 11 (-68107448517564) false = box11663_4_gram10_left := by decide +kernel

private def box11663_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram10_run0 0 0 8 11 (-68107448517564) true).map Grid.toRows)
private def box11663_4_gram10_right : Option (Grid 12) := box11663_4_gram10_rightRows.map Grid.ofRows
private theorem box11663_4_gram10_right_eq : splitChild? row11663Orientation.signs box11663_4_gram10_run0 0 0 8 11 (-68107448517564) true = box11663_4_gram10_right := by decide +kernel

private def box11663_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram10_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_4_gram11_run0 : Option (Grid 12) := box11663_4_gram11_run0Rows.map Grid.ofRows
private theorem box11663_4_gram11_run0_eq : (box11663_4_gram10_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380)) = box11663_4_gram11_run0 := by decide +kernel

private theorem box11663_4_gram11_run : box11663_4_gram10_left.bind (run row11663Orientation.signs 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380) = box11663_4_gram11_run0 :=
  box11663_4_gram11_run0_eq

def box11663_4_gram11 : Tree 12 := .close 17 0x61b9b198619891839380b1308130613090b8817090b687b380b370b360b3b083b380
private theorem box11663_4_gram11_checked : box11663_4_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram11_run (by decide +kernel)

private def box11663_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram10_right.bind (run row11663Orientation.signs 26 0x9031913093109183903193b891838163b3809380613090b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380))).map Grid.toRows)
private def box11663_4_gram12_run0 : Option (Grid 12) := box11663_4_gram12_run0Rows.map Grid.ofRows
private theorem box11663_4_gram12_run0_eq : (box11663_4_gram10_right.bind (run row11663Orientation.signs 26 0x9031913093109183903193b891838163b3809380613090b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380)) = box11663_4_gram12_run0 := by decide +kernel

private theorem box11663_4_gram12_run : box11663_4_gram10_right.bind (run row11663Orientation.signs 26 0x9031913093109183903193b891838163b3809380613090b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380) = box11663_4_gram12_run0 :=
  box11663_4_gram12_run0_eq

def box11663_4_gram12 : Tree 12 := .close 26 0x9031913093109183903193b891838163b3809380613090b860b8b89680b3b083b38096b8b89696b8b896908696b890b660b3b380
private theorem box11663_4_gram12_checked : box11663_4_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram12_run (by decide +kernel)

def box11663_4_gram10 : Tree 12 := .split 1 0x96b8 8 11 (-68107448517564) box11663_4_gram11 box11663_4_gram12
private theorem box11663_4_gram10_checked : box11663_4_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram10_run box11663_4_gram10_left_eq box11663_4_gram10_right_eq box11663_4_gram11_checked box11663_4_gram12_checked

private def box11663_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram9_right.bind (run row11663Orientation.signs 1 0xb380))).map Grid.toRows)
private def box11663_4_gram13_run0 : Option (Grid 12) := box11663_4_gram13_run0Rows.map Grid.ofRows
private theorem box11663_4_gram13_run0_eq : (box11663_4_gram9_right.bind (run row11663Orientation.signs 1 0xb380)) = box11663_4_gram13_run0 := by decide +kernel

private theorem box11663_4_gram13_run : box11663_4_gram9_right.bind (run row11663Orientation.signs 1 0xb380) = box11663_4_gram13_run0 :=
  box11663_4_gram13_run0_eq

private def box11663_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram13_run0 0 0 3 11 (83065933872042) false).map Grid.toRows)
private def box11663_4_gram13_left : Option (Grid 12) := box11663_4_gram13_leftRows.map Grid.ofRows
private theorem box11663_4_gram13_left_eq : splitChild? row11663Orientation.signs box11663_4_gram13_run0 0 0 3 11 (83065933872042) false = box11663_4_gram13_left := by decide +kernel

private def box11663_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram13_run0 0 0 3 11 (83065933872042) true).map Grid.toRows)
private def box11663_4_gram13_right : Option (Grid 12) := box11663_4_gram13_rightRows.map Grid.ofRows
private theorem box11663_4_gram13_right_eq : splitChild? row11663Orientation.signs box11663_4_gram13_run0 0 0 3 11 (83065933872042) true = box11663_4_gram13_right := by decide +kernel

private def box11663_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram13_left.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_4_gram14_run0 : Option (Grid 12) := box11663_4_gram14_run0Rows.map Grid.ofRows
private theorem box11663_4_gram14_run0_eq : (box11663_4_gram13_left.bind (run row11663Orientation.signs 1 0xb130)) = box11663_4_gram14_run0 := by decide +kernel

private theorem box11663_4_gram14_run : box11663_4_gram13_left.bind (run row11663Orientation.signs 1 0xb130) = box11663_4_gram14_run0 :=
  box11663_4_gram14_run0_eq

private def box11663_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram14_run0 0 0 8 11 (-64195575666552) false).map Grid.toRows)
private def box11663_4_gram14_left : Option (Grid 12) := box11663_4_gram14_leftRows.map Grid.ofRows
private theorem box11663_4_gram14_left_eq : splitChild? row11663Orientation.signs box11663_4_gram14_run0 0 0 8 11 (-64195575666552) false = box11663_4_gram14_left := by decide +kernel

private def box11663_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram14_run0 0 0 8 11 (-64195575666552) true).map Grid.toRows)
private def box11663_4_gram14_right : Option (Grid 12) := box11663_4_gram14_rightRows.map Grid.ofRows
private theorem box11663_4_gram14_right_eq : splitChild? row11663Orientation.signs box11663_4_gram14_run0 0 0 8 11 (-64195575666552) true = box11663_4_gram14_right := by decide +kernel

private def box11663_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram14_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_4_gram15_run0 : Option (Grid 12) := box11663_4_gram15_run0Rows.map Grid.ofRows
private theorem box11663_4_gram15_run0_eq : (box11663_4_gram14_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_4_gram15_run0 := by decide +kernel

private theorem box11663_4_gram15_run : box11663_4_gram14_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_4_gram15_run0 :=
  box11663_4_gram15_run0_eq

private def box11663_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram15_run0 0 0 0 11 (15766255122785) false).map Grid.toRows)
private def box11663_4_gram15_left : Option (Grid 12) := box11663_4_gram15_leftRows.map Grid.ofRows
private theorem box11663_4_gram15_left_eq : splitChild? row11663Orientation.signs box11663_4_gram15_run0 0 0 0 11 (15766255122785) false = box11663_4_gram15_left := by decide +kernel

private def box11663_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram15_run0 0 0 0 11 (15766255122785) true).map Grid.toRows)
private def box11663_4_gram15_right : Option (Grid 12) := box11663_4_gram15_rightRows.map Grid.ofRows
private theorem box11663_4_gram15_right_eq : splitChild? row11663Orientation.signs box11663_4_gram15_run0 0 0 0 11 (15766255122785) true = box11663_4_gram15_right := by decide +kernel

private def box11663_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram15_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_4_gram16_run0 : Option (Grid 12) := box11663_4_gram16_run0Rows.map Grid.ofRows
private theorem box11663_4_gram16_run0_eq : (box11663_4_gram15_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_4_gram16_run0 := by decide +kernel

private theorem box11663_4_gram16_run : box11663_4_gram15_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_4_gram16_run0 :=
  box11663_4_gram16_run0_eq

private def box11663_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram16_run0 0 0 3 11 (50485436899976) false).map Grid.toRows)
private def box11663_4_gram16_left : Option (Grid 12) := box11663_4_gram16_leftRows.map Grid.ofRows
private theorem box11663_4_gram16_left_eq : splitChild? row11663Orientation.signs box11663_4_gram16_run0 0 0 3 11 (50485436899976) false = box11663_4_gram16_left := by decide +kernel

private def box11663_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram16_run0 0 0 3 11 (50485436899976) true).map Grid.toRows)
private def box11663_4_gram16_right : Option (Grid 12) := box11663_4_gram16_rightRows.map Grid.ofRows
private theorem box11663_4_gram16_right_eq : splitChild? row11663Orientation.signs box11663_4_gram16_run0 0 0 3 11 (50485436899976) true = box11663_4_gram16_right := by decide +kernel

private def box11663_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram16_left.bind (run row11663Orientation.signs 9 0x904161989183813093b681b361b380b3b130))).map Grid.toRows)
private def box11663_4_gram17_run0 : Option (Grid 12) := box11663_4_gram17_run0Rows.map Grid.ofRows
private theorem box11663_4_gram17_run0_eq : (box11663_4_gram16_left.bind (run row11663Orientation.signs 9 0x904161989183813093b681b361b380b3b130)) = box11663_4_gram17_run0 := by decide +kernel

private theorem box11663_4_gram17_run : box11663_4_gram16_left.bind (run row11663Orientation.signs 9 0x904161989183813093b681b361b380b3b130) = box11663_4_gram17_run0 :=
  box11663_4_gram17_run0_eq

private def box11663_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram17_run0 0 0 8 11 (-87340893535873) false).map Grid.toRows)
private def box11663_4_gram17_left : Option (Grid 12) := box11663_4_gram17_leftRows.map Grid.ofRows
private theorem box11663_4_gram17_left_eq : splitChild? row11663Orientation.signs box11663_4_gram17_run0 0 0 8 11 (-87340893535873) false = box11663_4_gram17_left := by decide +kernel

private def box11663_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram17_run0 0 0 8 11 (-87340893535873) true).map Grid.toRows)
private def box11663_4_gram17_right : Option (Grid 12) := box11663_4_gram17_rightRows.map Grid.ofRows
private theorem box11663_4_gram17_right_eq : splitChild? row11663Orientation.signs box11663_4_gram17_run0 0 0 8 11 (-87340893535873) true = box11663_4_gram17_right := by decide +kernel

private def box11663_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram17_left.bind (run row11663Orientation.signs 4 0x9031913093b890b8))).map Grid.toRows)
private def box11663_4_gram18_run0 : Option (Grid 12) := box11663_4_gram18_run0Rows.map Grid.ofRows
private theorem box11663_4_gram18_run0_eq : (box11663_4_gram17_left.bind (run row11663Orientation.signs 4 0x9031913093b890b8)) = box11663_4_gram18_run0 := by decide +kernel

private theorem box11663_4_gram18_run : box11663_4_gram17_left.bind (run row11663Orientation.signs 4 0x9031913093b890b8) = box11663_4_gram18_run0 :=
  box11663_4_gram18_run0_eq

def box11663_4_gram18 : Tree 12 := .close 4 0x9031913093b890b8
private theorem box11663_4_gram18_checked : box11663_4_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram18_run (by decide +kernel)

private def box11663_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram17_right.bind (run row11663Orientation.signs 8 0x90319130931093b890b891b6b194b480))).map Grid.toRows)
private def box11663_4_gram19_run0 : Option (Grid 12) := box11663_4_gram19_run0Rows.map Grid.ofRows
private theorem box11663_4_gram19_run0_eq : (box11663_4_gram17_right.bind (run row11663Orientation.signs 8 0x90319130931093b890b891b6b194b480)) = box11663_4_gram19_run0 := by decide +kernel

private theorem box11663_4_gram19_run : box11663_4_gram17_right.bind (run row11663Orientation.signs 8 0x90319130931093b890b891b6b194b480) = box11663_4_gram19_run0 :=
  box11663_4_gram19_run0_eq

def box11663_4_gram19 : Tree 12 := .close 8 0x90319130931093b890b891b6b194b480
private theorem box11663_4_gram19_checked : box11663_4_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram19_run (by decide +kernel)

def box11663_4_gram17 : Tree 12 := .split 9 0x904161989183813093b681b361b380b3b130 8 11 (-87340893535873) box11663_4_gram18 box11663_4_gram19
private theorem box11663_4_gram17_checked : box11663_4_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram17_run box11663_4_gram17_left_eq box11663_4_gram17_right_eq box11663_4_gram18_checked box11663_4_gram19_checked

private def box11663_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram16_right.bind (run row11663Orientation.signs 14 0x61b991b8b1986198918393808130613090b881b380b360b3b830b130))).map Grid.toRows)
private def box11663_4_gram20_run0 : Option (Grid 12) := box11663_4_gram20_run0Rows.map Grid.ofRows
private theorem box11663_4_gram20_run0_eq : (box11663_4_gram16_right.bind (run row11663Orientation.signs 14 0x61b991b8b1986198918393808130613090b881b380b360b3b830b130)) = box11663_4_gram20_run0 := by decide +kernel

private theorem box11663_4_gram20_run : box11663_4_gram16_right.bind (run row11663Orientation.signs 14 0x61b991b8b1986198918393808130613090b881b380b360b3b830b130) = box11663_4_gram20_run0 :=
  box11663_4_gram20_run0_eq

def box11663_4_gram20 : Tree 12 := .close 14 0x61b991b8b1986198918393808130613090b881b380b360b3b830b130
private theorem box11663_4_gram20_checked : box11663_4_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram20_run (by decide +kernel)

def box11663_4_gram16 : Tree 12 := .split 1 0x90b6 3 11 (50485436899976) box11663_4_gram17 box11663_4_gram20
private theorem box11663_4_gram16_checked : box11663_4_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram16_run box11663_4_gram16_left_eq box11663_4_gram16_right_eq box11663_4_gram17_checked box11663_4_gram20_checked

private def box11663_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram15_right.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_4_gram21_run0 : Option (Grid 12) := box11663_4_gram21_run0Rows.map Grid.ofRows
private theorem box11663_4_gram21_run0_eq : (box11663_4_gram15_right.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_4_gram21_run0 := by decide +kernel

private theorem box11663_4_gram21_run : box11663_4_gram15_right.bind (run row11663Orientation.signs 1 0x90b6) = box11663_4_gram21_run0 :=
  box11663_4_gram21_run0_eq

private def box11663_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram21_run0 0 0 3 11 (50485436899976) false).map Grid.toRows)
private def box11663_4_gram21_left : Option (Grid 12) := box11663_4_gram21_leftRows.map Grid.ofRows
private theorem box11663_4_gram21_left_eq : splitChild? row11663Orientation.signs box11663_4_gram21_run0 0 0 3 11 (50485436899976) false = box11663_4_gram21_left := by decide +kernel

private def box11663_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram21_run0 0 0 3 11 (50485436899976) true).map Grid.toRows)
private def box11663_4_gram21_right : Option (Grid 12) := box11663_4_gram21_rightRows.map Grid.ofRows
private theorem box11663_4_gram21_right_eq : splitChild? row11663Orientation.signs box11663_4_gram21_run0 0 0 3 11 (50485436899976) true = box11663_4_gram21_right := by decide +kernel

private def box11663_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram21_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b26332b0b26332b0b263326091836032326093b681b361b360b3b130))).map Grid.toRows)
private def box11663_4_gram22_run0 : Option (Grid 12) := box11663_4_gram22_run0Rows.map Grid.ofRows
private theorem box11663_4_gram22_run0_eq : (box11663_4_gram21_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b26332b0b26332b0b263326091836032326093b681b361b360b3b130)) = box11663_4_gram22_run0 := by decide +kernel

private theorem box11663_4_gram22_run : box11663_4_gram21_left.bind (run row11663Orientation.signs 18 0xb26332b0b26332b0b26332b0b26332b0b263326091836032326093b681b361b360b3b130) = box11663_4_gram22_run0 :=
  box11663_4_gram22_run0_eq

private def box11663_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram22_run0 0 0 8 11 (-87340893535873) false).map Grid.toRows)
private def box11663_4_gram22_left : Option (Grid 12) := box11663_4_gram22_leftRows.map Grid.ofRows
private theorem box11663_4_gram22_left_eq : splitChild? row11663Orientation.signs box11663_4_gram22_run0 0 0 8 11 (-87340893535873) false = box11663_4_gram22_left := by decide +kernel

private def box11663_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram22_run0 0 0 8 11 (-87340893535873) true).map Grid.toRows)
private def box11663_4_gram22_right : Option (Grid 12) := box11663_4_gram22_rightRows.map Grid.ofRows
private theorem box11663_4_gram22_right_eq : splitChild? row11663Orientation.signs box11663_4_gram22_run0 0 0 8 11 (-87340893535873) true = box11663_4_gram22_right := by decide +kernel

private def box11663_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram22_left.bind (run row11663Orientation.signs 14 0x61b9b19861989183613232b0213096b893b863b8b28681b382b032b0))).map Grid.toRows)
private def box11663_4_gram23_run0 : Option (Grid 12) := box11663_4_gram23_run0Rows.map Grid.ofRows
private theorem box11663_4_gram23_run0_eq : (box11663_4_gram22_left.bind (run row11663Orientation.signs 14 0x61b9b19861989183613232b0213096b893b863b8b28681b382b032b0)) = box11663_4_gram23_run0 := by decide +kernel

private theorem box11663_4_gram23_run : box11663_4_gram22_left.bind (run row11663Orientation.signs 14 0x61b9b19861989183613232b0213096b893b863b8b28681b382b032b0) = box11663_4_gram23_run0 :=
  box11663_4_gram23_run0_eq

def box11663_4_gram23 : Tree 12 := .close 14 0x61b9b19861989183613232b0213096b893b863b8b28681b382b032b0
private theorem box11663_4_gram23_checked : box11663_4_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram23_run (by decide +kernel)

private def box11663_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram22_right.bind (run row11663Orientation.signs 9 0x9381931081b9b19881939183903193b890b8))).map Grid.toRows)
private def box11663_4_gram24_run0 : Option (Grid 12) := box11663_4_gram24_run0Rows.map Grid.ofRows
private theorem box11663_4_gram24_run0_eq : (box11663_4_gram22_right.bind (run row11663Orientation.signs 9 0x9381931081b9b19881939183903193b890b8)) = box11663_4_gram24_run0 := by decide +kernel

private theorem box11663_4_gram24_run : box11663_4_gram22_right.bind (run row11663Orientation.signs 9 0x9381931081b9b19881939183903193b890b8) = box11663_4_gram24_run0 :=
  box11663_4_gram24_run0_eq

def box11663_4_gram24 : Tree 12 := .close 9 0x9381931081b9b19881939183903193b890b8
private theorem box11663_4_gram24_checked : box11663_4_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram24_run (by decide +kernel)

def box11663_4_gram22 : Tree 12 := .split 18 0xb26332b0b26332b0b26332b0b26332b0b263326091836032326093b681b361b360b3b130 8 11 (-87340893535873) box11663_4_gram23 box11663_4_gram24
private theorem box11663_4_gram22_checked : box11663_4_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram22_run box11663_4_gram22_left_eq box11663_4_gram22_right_eq box11663_4_gram23_checked box11663_4_gram24_checked

private def box11663_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram21_right.bind (run row11663Orientation.signs 2 0x81b3b130))).map Grid.toRows)
private def box11663_4_gram25_run0 : Option (Grid 12) := box11663_4_gram25_run0Rows.map Grid.ofRows
private theorem box11663_4_gram25_run0_eq : (box11663_4_gram21_right.bind (run row11663Orientation.signs 2 0x81b3b130)) = box11663_4_gram25_run0 := by decide +kernel

private theorem box11663_4_gram25_run : box11663_4_gram21_right.bind (run row11663Orientation.signs 2 0x81b3b130) = box11663_4_gram25_run0 :=
  box11663_4_gram25_run0_eq

private def box11663_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram25_run0 0 0 8 11 (-87340893535873) false).map Grid.toRows)
private def box11663_4_gram25_left : Option (Grid 12) := box11663_4_gram25_leftRows.map Grid.ofRows
private theorem box11663_4_gram25_left_eq : splitChild? row11663Orientation.signs box11663_4_gram25_run0 0 0 8 11 (-87340893535873) false = box11663_4_gram25_left := by decide +kernel

private def box11663_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram25_run0 0 0 8 11 (-87340893535873) true).map Grid.toRows)
private def box11663_4_gram25_right : Option (Grid 12) := box11663_4_gram25_rightRows.map Grid.ofRows
private theorem box11663_4_gram25_right_eq : splitChild? row11663Orientation.signs box11663_4_gram25_run0 0 0 8 11 (-87340893535873) true = box11663_4_gram25_right := by decide +kernel

private def box11663_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram25_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3))).map Grid.toRows)
private def box11663_4_gram26_run0 : Option (Grid 12) := box11663_4_gram26_run0Rows.map Grid.ofRows
private theorem box11663_4_gram26_run0_eq : (box11663_4_gram25_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3)) = box11663_4_gram26_run0 := by decide +kernel

private theorem box11663_4_gram26_run : box11663_4_gram25_left.bind (run row11663Orientation.signs 8 0x81b991b8b19891839380813090b880b3) = box11663_4_gram26_run0 :=
  box11663_4_gram26_run0_eq

def box11663_4_gram26 : Tree 12 := .close 8 0x81b991b8b19891839380813090b880b3
private theorem box11663_4_gram26_checked : box11663_4_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram26_run (by decide +kernel)

private def box11663_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram25_right.bind (run row11663Orientation.signs 12 0x31909130931090319380913090319183938093b890b880b3))).map Grid.toRows)
private def box11663_4_gram27_run0 : Option (Grid 12) := box11663_4_gram27_run0Rows.map Grid.ofRows
private theorem box11663_4_gram27_run0_eq : (box11663_4_gram25_right.bind (run row11663Orientation.signs 12 0x31909130931090319380913090319183938093b890b880b3)) = box11663_4_gram27_run0 := by decide +kernel

private theorem box11663_4_gram27_run : box11663_4_gram25_right.bind (run row11663Orientation.signs 12 0x31909130931090319380913090319183938093b890b880b3) = box11663_4_gram27_run0 :=
  box11663_4_gram27_run0_eq

def box11663_4_gram27 : Tree 12 := .close 12 0x31909130931090319380913090319183938093b890b880b3
private theorem box11663_4_gram27_checked : box11663_4_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram27_run (by decide +kernel)

def box11663_4_gram25 : Tree 12 := .split 2 0x81b3b130 8 11 (-87340893535873) box11663_4_gram26 box11663_4_gram27
private theorem box11663_4_gram25_checked : box11663_4_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram25_run box11663_4_gram25_left_eq box11663_4_gram25_right_eq box11663_4_gram26_checked box11663_4_gram27_checked

def box11663_4_gram21 : Tree 12 := .split 1 0x90b6 3 11 (50485436899976) box11663_4_gram22 box11663_4_gram25
private theorem box11663_4_gram21_checked : box11663_4_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram21_run box11663_4_gram21_left_eq box11663_4_gram21_right_eq box11663_4_gram22_checked box11663_4_gram25_checked

def box11663_4_gram15 : Tree 12 := .split 1 0x96b8 0 11 (15766255122785) box11663_4_gram16 box11663_4_gram21
private theorem box11663_4_gram15_checked : box11663_4_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram15_run box11663_4_gram15_left_eq box11663_4_gram15_right_eq box11663_4_gram16_checked box11663_4_gram21_checked

private def box11663_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram14_right.bind (run row11663Orientation.signs 17 0xb0989031913093b890b8b8969183903196b893b893b690b6b89681b396b8b89696b8))).map Grid.toRows)
private def box11663_4_gram28_run0 : Option (Grid 12) := box11663_4_gram28_run0Rows.map Grid.ofRows
private theorem box11663_4_gram28_run0_eq : (box11663_4_gram14_right.bind (run row11663Orientation.signs 17 0xb0989031913093b890b8b8969183903196b893b893b690b6b89681b396b8b89696b8)) = box11663_4_gram28_run0 := by decide +kernel

private theorem box11663_4_gram28_run : box11663_4_gram14_right.bind (run row11663Orientation.signs 17 0xb0989031913093b890b8b8969183903196b893b893b690b6b89681b396b8b89696b8) = box11663_4_gram28_run0 :=
  box11663_4_gram28_run0_eq

def box11663_4_gram28 : Tree 12 := .close 17 0xb0989031913093b890b8b8969183903196b893b893b690b6b89681b396b8b89696b8
private theorem box11663_4_gram28_checked : box11663_4_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram28_run (by decide +kernel)

def box11663_4_gram14 : Tree 12 := .split 1 0xb130 8 11 (-64195575666552) box11663_4_gram15 box11663_4_gram28
private theorem box11663_4_gram14_checked : box11663_4_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram14_run box11663_4_gram14_left_eq box11663_4_gram14_right_eq box11663_4_gram15_checked box11663_4_gram28_checked

private def box11663_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram13_right.bind (run row11663Orientation.signs 4 0xb170b13070b3b083))).map Grid.toRows)
private def box11663_4_gram29_run0 : Option (Grid 12) := box11663_4_gram29_run0Rows.map Grid.ofRows
private theorem box11663_4_gram29_run0_eq : (box11663_4_gram13_right.bind (run row11663Orientation.signs 4 0xb170b13070b3b083)) = box11663_4_gram29_run0 := by decide +kernel

private theorem box11663_4_gram29_run : box11663_4_gram13_right.bind (run row11663Orientation.signs 4 0xb170b13070b3b083) = box11663_4_gram29_run0 :=
  box11663_4_gram29_run0_eq

private def box11663_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram29_run0 0 0 8 11 (-56009978257687) false).map Grid.toRows)
private def box11663_4_gram29_left : Option (Grid 12) := box11663_4_gram29_leftRows.map Grid.ofRows
private theorem box11663_4_gram29_left_eq : splitChild? row11663Orientation.signs box11663_4_gram29_run0 0 0 8 11 (-56009978257687) false = box11663_4_gram29_left := by decide +kernel

private def box11663_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram29_run0 0 0 8 11 (-56009978257687) true).map Grid.toRows)
private def box11663_4_gram29_right : Option (Grid 12) := box11663_4_gram29_rightRows.map Grid.ofRows
private theorem box11663_4_gram29_right_eq : splitChild? row11663Orientation.signs box11663_4_gram29_run0 0 0 8 11 (-56009978257687) true = box11663_4_gram29_right := by decide +kernel

private def box11663_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram29_left.bind (run row11663Orientation.signs 27 0x61b996b8b19891b66170b830b130813060b8619880b370b360b39183708387b076b0b380813096b893b881b380b370b360b3b083b380))).map Grid.toRows)
private def box11663_4_gram30_run0 : Option (Grid 12) := box11663_4_gram30_run0Rows.map Grid.ofRows
private theorem box11663_4_gram30_run0_eq : (box11663_4_gram29_left.bind (run row11663Orientation.signs 27 0x61b996b8b19891b66170b830b130813060b8619880b370b360b39183708387b076b0b380813096b893b881b380b370b360b3b083b380)) = box11663_4_gram30_run0 := by decide +kernel

private theorem box11663_4_gram30_run : box11663_4_gram29_left.bind (run row11663Orientation.signs 27 0x61b996b8b19891b66170b830b130813060b8619880b370b360b39183708387b076b0b380813096b893b881b380b370b360b3b083b380) = box11663_4_gram30_run0 :=
  box11663_4_gram30_run0_eq

def box11663_4_gram30 : Tree 12 := .close 27 0x61b996b8b19891b66170b830b130813060b8619880b370b360b39183708387b076b0b380813096b893b881b380b370b360b3b083b380
private theorem box11663_4_gram30_checked : box11663_4_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box11663_4_gram30_run (by decide +kernel)

private def box11663_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_gram29_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_4_gram31_run0 : Option (Grid 12) := box11663_4_gram31_run0Rows.map Grid.ofRows
private theorem box11663_4_gram31_run0_eq : (box11663_4_gram29_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_4_gram31_run0 := by decide +kernel

private theorem box11663_4_gram31_run : box11663_4_gram29_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_4_gram31_run0 :=
  box11663_4_gram31_run0_eq

def box11663_4_gram31 : Tree 12 := .close 1 0xb986
private theorem box11663_4_gram31_checked : box11663_4_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box11663_4_gram31_run (by decide +kernel)

def box11663_4_gram29 : Tree 12 := .split 4 0xb170b13070b3b083 8 11 (-56009978257687) box11663_4_gram30 box11663_4_gram31
private theorem box11663_4_gram29_checked : box11663_4_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram29_run box11663_4_gram29_left_eq box11663_4_gram29_right_eq box11663_4_gram30_checked box11663_4_gram31_checked

def box11663_4_gram13 : Tree 12 := .split 1 0xb380 3 11 (83065933872042) box11663_4_gram14 box11663_4_gram29
private theorem box11663_4_gram13_checked : box11663_4_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram13_run box11663_4_gram13_left_eq box11663_4_gram13_right_eq box11663_4_gram14_checked box11663_4_gram29_checked

def box11663_4_gram9 : Tree 12 := .split 0 0x0 0 11 (-22207506387293) box11663_4_gram10 box11663_4_gram13
private theorem box11663_4_gram9_checked : box11663_4_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_4_gram9_run box11663_4_gram9_left_eq box11663_4_gram9_right_eq box11663_4_gram10_checked box11663_4_gram13_checked

def box11663_4_gram1 : Tree 12 := .split 0 0x0 8 11 (-110486211405194) box11663_4_gram2 box11663_4_gram9
theorem box11663_4_gram1_checked : box11663_4_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_4_gram1_run box11663_4_gram1_left_eq box11663_4_gram1_right_eq box11663_4_gram2_checked box11663_4_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
