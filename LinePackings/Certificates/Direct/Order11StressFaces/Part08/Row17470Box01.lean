module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17470 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17470_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17470Pattern row17470Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box17470_1_start : Option (Grid 11) := box17470_1_startRows.map Grid.ofRows
private theorem box17470_1_start_eq : (some (angleStart row17470Pattern row17470Cuts (194647598996347, 195077464062342))) = box17470_1_start := by decide +kernel

private def box17470_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_start.bind (run row17470Orientation.signs 8 0x53a8a275926582656072956270622130))).map Grid.toRows)
private def box17470_1_gram0_run0 : Option (Grid 11) := box17470_1_gram0_run0Rows.map Grid.ofRows
private theorem box17470_1_gram0_run0_eq : (box17470_1_start.bind (run row17470Orientation.signs 8 0x53a8a275926582656072956270622130)) = box17470_1_gram0_run0 := by decide +kernel

private theorem box17470_1_gram0_run : box17470_1_start.bind (run row17470Orientation.signs 8 0x53a8a275926582656072956270622130) = box17470_1_gram0_run0 :=
  box17470_1_gram0_run0_eq

private def box17470_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram0_run0 0 0 0 5 (93558279990563) false).map Grid.toRows)
private def box17470_1_gram0_left : Option (Grid 11) := box17470_1_gram0_leftRows.map Grid.ofRows
private theorem box17470_1_gram0_left_eq : splitChild? row17470Orientation.signs box17470_1_gram0_run0 0 0 0 5 (93558279990563) false = box17470_1_gram0_left := by decide +kernel

private def box17470_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram0_run0 0 0 0 5 (93558279990563) true).map Grid.toRows)
private def box17470_1_gram0_right : Option (Grid 11) := box17470_1_gram0_rightRows.map Grid.ofRows
private theorem box17470_1_gram0_right_eq : splitChild? row17470Orientation.signs box17470_1_gram0_run0 0 0 0 5 (93558279990563) true = box17470_1_gram0_right := by decide +kernel

private def box17470_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram0_left.bind (run row17470Orientation.signs 4 0x8265906260528650))).map Grid.toRows)
private def box17470_1_gram1_run0 : Option (Grid 11) := box17470_1_gram1_run0Rows.map Grid.ofRows
private theorem box17470_1_gram1_run0_eq : (box17470_1_gram0_left.bind (run row17470Orientation.signs 4 0x8265906260528650)) = box17470_1_gram1_run0 := by decide +kernel

private theorem box17470_1_gram1_run : box17470_1_gram0_left.bind (run row17470Orientation.signs 4 0x8265906260528650) = box17470_1_gram1_run0 :=
  box17470_1_gram1_run0_eq

private def box17470_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram1_run0 0 0 3 5 (-108695101577011) false).map Grid.toRows)
private def box17470_1_gram1_left : Option (Grid 11) := box17470_1_gram1_leftRows.map Grid.ofRows
private theorem box17470_1_gram1_left_eq : splitChild? row17470Orientation.signs box17470_1_gram1_run0 0 0 3 5 (-108695101577011) false = box17470_1_gram1_left := by decide +kernel

private def box17470_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram1_run0 0 0 3 5 (-108695101577011) true).map Grid.toRows)
private def box17470_1_gram1_right : Option (Grid 11) := box17470_1_gram1_rightRows.map Grid.ofRows
private theorem box17470_1_gram1_right_eq : splitChild? row17470Orientation.signs box17470_1_gram1_run0 0 0 3 5 (-108695101577011) true = box17470_1_gram1_right := by decide +kernel

private def box17470_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285))).map Grid.toRows)
private def box17470_1_gram2_run0 : Option (Grid 11) := box17470_1_gram2_run0Rows.map Grid.ofRows
private theorem box17470_1_gram2_run0_eq : (box17470_1_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285)) = box17470_1_gram2_run0 := by decide +kernel

private theorem box17470_1_gram2_run : box17470_1_gram1_left.bind (run row17470Orientation.signs 5 0xa04151a4a17221303285) = box17470_1_gram2_run0 :=
  box17470_1_gram2_run0_eq

private def box17470_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram2_run0 0 0 0 5 (42798687954673) false).map Grid.toRows)
private def box17470_1_gram2_left : Option (Grid 11) := box17470_1_gram2_leftRows.map Grid.ofRows
private theorem box17470_1_gram2_left_eq : splitChild? row17470Orientation.signs box17470_1_gram2_run0 0 0 0 5 (42798687954673) false = box17470_1_gram2_left := by decide +kernel

private def box17470_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram2_run0 0 0 0 5 (42798687954673) true).map Grid.toRows)
private def box17470_1_gram2_right : Option (Grid 11) := box17470_1_gram2_rightRows.map Grid.ofRows
private theorem box17470_1_gram2_right_eq : splitChild? row17470Orientation.signs box17470_1_gram2_run0 0 0 0 5 (42798687954673) true = box17470_1_gram2_right := by decide +kernel

private def box17470_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram2_left.bind (run row17470Orientation.signs 8 0xa194a1838172a980915021303285876582659065a0526052958086505120))).map Grid.toRows)
private def box17470_1_gram3_run0 : Option (Grid 11) := box17470_1_gram3_run0Rows.map Grid.ofRows
private theorem box17470_1_gram3_run0_eq : (box17470_1_gram2_left.bind (run row17470Orientation.signs 8 0xa194a1838172a980915021303285876582659065a0526052958086505120)) = box17470_1_gram3_run0 := by decide +kernel

private def box17470_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram3_run0.bind (run row17470Orientation.signs 7 0xa194a1838172a980915021303285))).map Grid.toRows)
private def box17470_1_gram3_run8 : Option (Grid 11) := box17470_1_gram3_run8Rows.map Grid.ofRows
private theorem box17470_1_gram3_run8_eq : (box17470_1_gram3_run0.bind (run row17470Orientation.signs 7 0xa194a1838172a980915021303285)) = box17470_1_gram3_run8 := by decide +kernel

private theorem box17470_1_gram3_run : box17470_1_gram2_left.bind (run row17470Orientation.signs 15 0xa194a1838172a980915021303285876582659065a0526052958086505120) = box17470_1_gram3_run8 :=
  run_from_eq row17470Orientation.signs 8 7 0xa194a1838172a980915021303285876582659065a0526052958086505120 box17470_1_gram3_run0_eq (box17470_1_gram3_run8_eq)

def box17470_1_gram3 : Tree 11 := .close 15 0xa194a1838172a980915021303285876582659065a0526052958086505120
private theorem box17470_1_gram3_checked : box17470_1_gram3.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram3_run (by decide +kernel)

private def box17470_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram2_right.bind (run row17470Orientation.signs 2 0x61209065))).map Grid.toRows)
private def box17470_1_gram4_run0 : Option (Grid 11) := box17470_1_gram4_run0Rows.map Grid.ofRows
private theorem box17470_1_gram4_run0_eq : (box17470_1_gram2_right.bind (run row17470Orientation.signs 2 0x61209065)) = box17470_1_gram4_run0 := by decide +kernel

private theorem box17470_1_gram4_run : box17470_1_gram2_right.bind (run row17470Orientation.signs 2 0x61209065) = box17470_1_gram4_run0 :=
  box17470_1_gram4_run0_eq

private def box17470_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram4_run0 0 0 3 5 (-151886282819677) false).map Grid.toRows)
private def box17470_1_gram4_left : Option (Grid 11) := box17470_1_gram4_leftRows.map Grid.ofRows
private theorem box17470_1_gram4_left_eq : splitChild? row17470Orientation.signs box17470_1_gram4_run0 0 0 3 5 (-151886282819677) false = box17470_1_gram4_left := by decide +kernel

private def box17470_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram4_run0 0 0 3 5 (-151886282819677) true).map Grid.toRows)
private def box17470_1_gram4_right : Option (Grid 11) := box17470_1_gram4_rightRows.map Grid.ofRows
private theorem box17470_1_gram4_right_eq : splitChild? row17470Orientation.signs box17470_1_gram4_run0 0 0 3 5 (-151886282819677) true = box17470_1_gram4_right := by decide +kernel

private def box17470_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram4_left.bind (run row17470Orientation.signs 8 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4a183518381722130a37532758753a053))).map Grid.toRows)
private def box17470_1_gram5_run0 : Option (Grid 11) := box17470_1_gram5_run0Rows.map Grid.ofRows
private theorem box17470_1_gram5_run0_eq : (box17470_1_gram4_left.bind (run row17470Orientation.signs 8 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4a183518381722130a37532758753a053)) = box17470_1_gram5_run0 := by decide +kernel

private def box17470_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram5_run0.bind (run row17470Orientation.signs 8 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4))).map Grid.toRows)
private def box17470_1_gram5_run8 : Option (Grid 11) := box17470_1_gram5_run8Rows.map Grid.ofRows
private theorem box17470_1_gram5_run8_eq : (box17470_1_gram5_run0.bind (run row17470Orientation.signs 8 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4)) = box17470_1_gram5_run8 := by decide +kernel

private def box17470_1_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram5_run8.bind (run row17470Orientation.signs 7 0xa194a980916590419580615040a1))).map Grid.toRows)
private def box17470_1_gram5_run16 : Option (Grid 11) := box17470_1_gram5_run16Rows.map Grid.ofRows
private theorem box17470_1_gram5_run16_eq : (box17470_1_gram5_run8.bind (run row17470Orientation.signs 7 0xa194a980916590419580615040a1)) = box17470_1_gram5_run16 := by decide +kernel

private theorem box17470_1_gram5_run : box17470_1_gram4_left.bind (run row17470Orientation.signs 23 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4a183518381722130a37532758753a053) = box17470_1_gram5_run16 :=
  run_from_eq row17470Orientation.signs 8 15 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4a183518381722130a37532758753a053 box17470_1_gram5_run0_eq (run_from_eq row17470Orientation.signs 8 7 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4 box17470_1_gram5_run8_eq (box17470_1_gram5_run16_eq))

def box17470_1_gram5 : Tree 11 := .close 23 0xa194a980916590419580615040a19041a1838172617240a1215091a451a4a183518381722130a37532758753a053
private theorem box17470_1_gram5_checked : box17470_1_gram5.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram5_run (by decide +kernel)

private def box17470_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753))).map Grid.toRows)
private def box17470_1_gram6_run0 : Option (Grid 11) := box17470_1_gram6_run0Rows.map Grid.ofRows
private theorem box17470_1_gram6_run0_eq : (box17470_1_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753)) = box17470_1_gram6_run0 := by decide +kernel

private theorem box17470_1_gram6_run : box17470_1_gram4_right.bind (run row17470Orientation.signs 6 0xa87587a351838172a3758753) = box17470_1_gram6_run0 :=
  box17470_1_gram6_run0_eq

private def box17470_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram6_run0 0 0 0 5 (68178483972618) false).map Grid.toRows)
private def box17470_1_gram6_left : Option (Grid 11) := box17470_1_gram6_leftRows.map Grid.ofRows
private theorem box17470_1_gram6_left_eq : splitChild? row17470Orientation.signs box17470_1_gram6_run0 0 0 0 5 (68178483972618) false = box17470_1_gram6_left := by decide +kernel

private def box17470_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram6_run0 0 0 0 5 (68178483972618) true).map Grid.toRows)
private def box17470_1_gram6_right : Option (Grid 11) := box17470_1_gram6_rightRows.map Grid.ofRows
private theorem box17470_1_gram6_right_eq : splitChild? row17470Orientation.signs box17470_1_gram6_run0 0 0 0 5 (68178483972618) true = box17470_1_gram6_right := by decide +kernel

private def box17470_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram6_left.bind (run row17470Orientation.signs 8 0xa194a98091659065a18361726052958061505130))).map Grid.toRows)
private def box17470_1_gram7_run0 : Option (Grid 11) := box17470_1_gram7_run0Rows.map Grid.ofRows
private theorem box17470_1_gram7_run0_eq : (box17470_1_gram6_left.bind (run row17470Orientation.signs 8 0xa194a98091659065a18361726052958061505130)) = box17470_1_gram7_run0 := by decide +kernel

private def box17470_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram7_run0.bind (run row17470Orientation.signs 2 0xa194a980))).map Grid.toRows)
private def box17470_1_gram7_run8 : Option (Grid 11) := box17470_1_gram7_run8Rows.map Grid.ofRows
private theorem box17470_1_gram7_run8_eq : (box17470_1_gram7_run0.bind (run row17470Orientation.signs 2 0xa194a980)) = box17470_1_gram7_run8 := by decide +kernel

private theorem box17470_1_gram7_run : box17470_1_gram6_left.bind (run row17470Orientation.signs 10 0xa194a98091659065a18361726052958061505130) = box17470_1_gram7_run8 :=
  run_from_eq row17470Orientation.signs 8 2 0xa194a98091659065a18361726052958061505130 box17470_1_gram7_run0_eq (box17470_1_gram7_run8_eq)

def box17470_1_gram7 : Tree 11 := .close 10 0xa194a98091659065a18361726052958061505130
private theorem box17470_1_gram7_checked : box17470_1_gram7.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram7_run (by decide +kernel)

private def box17470_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram6_right.bind (run row17470Orientation.signs 8 0xa194a980916590659041958061509582617240a18250906591a4a183a083a0538172805221505130))).map Grid.toRows)
private def box17470_1_gram8_run0 : Option (Grid 11) := box17470_1_gram8_run0Rows.map Grid.ofRows
private theorem box17470_1_gram8_run0_eq : (box17470_1_gram6_right.bind (run row17470Orientation.signs 8 0xa194a980916590659041958061509582617240a18250906591a4a183a083a0538172805221505130)) = box17470_1_gram8_run0 := by decide +kernel

private def box17470_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram8_run0.bind (run row17470Orientation.signs 8 0xa194a980916590659041958061509582617240a182509065))).map Grid.toRows)
private def box17470_1_gram8_run8 : Option (Grid 11) := box17470_1_gram8_run8Rows.map Grid.ofRows
private theorem box17470_1_gram8_run8_eq : (box17470_1_gram8_run0.bind (run row17470Orientation.signs 8 0xa194a980916590659041958061509582617240a182509065)) = box17470_1_gram8_run8 := by decide +kernel

private def box17470_1_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram8_run8.bind (run row17470Orientation.signs 4 0xa194a98091659065))).map Grid.toRows)
private def box17470_1_gram8_run16 : Option (Grid 11) := box17470_1_gram8_run16Rows.map Grid.ofRows
private theorem box17470_1_gram8_run16_eq : (box17470_1_gram8_run8.bind (run row17470Orientation.signs 4 0xa194a98091659065)) = box17470_1_gram8_run16 := by decide +kernel

private theorem box17470_1_gram8_run : box17470_1_gram6_right.bind (run row17470Orientation.signs 20 0xa194a980916590659041958061509582617240a18250906591a4a183a083a0538172805221505130) = box17470_1_gram8_run16 :=
  run_from_eq row17470Orientation.signs 8 12 0xa194a980916590659041958061509582617240a18250906591a4a183a083a0538172805221505130 box17470_1_gram8_run0_eq (run_from_eq row17470Orientation.signs 8 4 0xa194a980916590659041958061509582617240a182509065 box17470_1_gram8_run8_eq (box17470_1_gram8_run16_eq))

def box17470_1_gram8 : Tree 11 := .close 20 0xa194a980916590659041958061509582617240a18250906591a4a183a083a0538172805221505130
private theorem box17470_1_gram8_checked : box17470_1_gram8.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram8_run (by decide +kernel)

def box17470_1_gram6 : Tree 11 := .split 6 0xa87587a351838172a3758753 0 5 (68178483972618) box17470_1_gram7 box17470_1_gram8
private theorem box17470_1_gram6_checked : box17470_1_gram6.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram6_run box17470_1_gram6_left_eq box17470_1_gram6_right_eq box17470_1_gram7_checked box17470_1_gram8_checked

def box17470_1_gram4 : Tree 11 := .split 2 0x61209065 3 5 (-151886282819677) box17470_1_gram5 box17470_1_gram6
private theorem box17470_1_gram4_checked : box17470_1_gram4.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram4_run box17470_1_gram4_left_eq box17470_1_gram4_right_eq box17470_1_gram5_checked box17470_1_gram6_checked

def box17470_1_gram2 : Tree 11 := .split 5 0xa04151a4a17221303285 0 5 (42798687954673) box17470_1_gram3 box17470_1_gram4
private theorem box17470_1_gram2_checked : box17470_1_gram2.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram2_run box17470_1_gram2_left_eq box17470_1_gram2_right_eq box17470_1_gram3_checked box17470_1_gram4_checked

private def box17470_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753))).map Grid.toRows)
private def box17470_1_gram9_run0 : Option (Grid 11) := box17470_1_gram9_run0Rows.map Grid.ofRows
private theorem box17470_1_gram9_run0_eq : (box17470_1_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753)) = box17470_1_gram9_run0 := by decide +kernel

private theorem box17470_1_gram9_run : box17470_1_gram1_right.bind (run row17470Orientation.signs 4 0x6072708563758753) = box17470_1_gram9_run0 :=
  box17470_1_gram9_run0_eq

private def box17470_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram9_run0 0 0 0 5 (42798687954673) false).map Grid.toRows)
private def box17470_1_gram9_left : Option (Grid 11) := box17470_1_gram9_leftRows.map Grid.ofRows
private theorem box17470_1_gram9_left_eq : splitChild? row17470Orientation.signs box17470_1_gram9_run0 0 0 0 5 (42798687954673) false = box17470_1_gram9_left := by decide +kernel

private def box17470_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram9_run0 0 0 0 5 (42798687954673) true).map Grid.toRows)
private def box17470_1_gram9_right : Option (Grid 11) := box17470_1_gram9_rightRows.map Grid.ofRows
private theorem box17470_1_gram9_right_eq : splitChild? row17470Orientation.signs box17470_1_gram9_run0 0 0 0 5 (42798687954673) true = box17470_1_gram9_right := by decide +kernel

private def box17470_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram9_left.bind (run row17470Orientation.signs 2 0x60536350))).map Grid.toRows)
private def box17470_1_gram10_run0 : Option (Grid 11) := box17470_1_gram10_run0Rows.map Grid.ofRows
private theorem box17470_1_gram10_run0_eq : (box17470_1_gram9_left.bind (run row17470Orientation.signs 2 0x60536350)) = box17470_1_gram10_run0 := by decide +kernel

private theorem box17470_1_gram10_run : box17470_1_gram9_left.bind (run row17470Orientation.signs 2 0x60536350) = box17470_1_gram10_run0 :=
  box17470_1_gram10_run0_eq

def box17470_1_gram10 : Tree 11 := .close 2 0x60536350
private theorem box17470_1_gram10_checked : box17470_1_gram10.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram10_run (by decide +kernel)

private theorem box17470_1_gram11_run : box17470_1_gram9_right.bind (run row17470Orientation.signs 0 0x0) = box17470_1_gram9_right :=
  run_from_zero row17470Orientation.signs 0 box17470_1_gram9_right

private def box17470_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram9_right 0 0 3 5 (-68533308617625) false).map Grid.toRows)
private def box17470_1_gram11_left : Option (Grid 11) := box17470_1_gram11_leftRows.map Grid.ofRows
private theorem box17470_1_gram11_left_eq : splitChild? row17470Orientation.signs box17470_1_gram9_right 0 0 3 5 (-68533308617625) false = box17470_1_gram11_left := by decide +kernel

private def box17470_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram9_right 0 0 3 5 (-68533308617625) true).map Grid.toRows)
private def box17470_1_gram11_right : Option (Grid 11) := box17470_1_gram11_rightRows.map Grid.ofRows
private theorem box17470_1_gram11_right_eq : splitChild? row17470Orientation.signs box17470_1_gram9_right 0 0 3 5 (-68533308617625) true = box17470_1_gram11_right := by decide +kernel

private def box17470_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram11_left.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a172617251729580613021309065607232707085a875a3758753))).map Grid.toRows)
private def box17470_1_gram12_run0 : Option (Grid 11) := box17470_1_gram12_run0Rows.map Grid.ofRows
private theorem box17470_1_gram12_run0_eq : (box17470_1_gram11_left.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a172617251729580613021309065607232707085a875a3758753)) = box17470_1_gram12_run0 := by decide +kernel

private def box17470_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram12_run0.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a1726172517295806130))).map Grid.toRows)
private def box17470_1_gram12_run8 : Option (Grid 11) := box17470_1_gram12_run8Rows.map Grid.ofRows
private theorem box17470_1_gram12_run8_eq : (box17470_1_gram12_run0.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a1726172517295806130)) = box17470_1_gram12_run8 := by decide +kernel

private def box17470_1_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram12_run8.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953))).map Grid.toRows)
private def box17470_1_gram12_run16 : Option (Grid 11) := box17470_1_gram12_run16Rows.map Grid.ofRows
private theorem box17470_1_gram12_run16_eq : (box17470_1_gram12_run8.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953)) = box17470_1_gram12_run16 := by decide +kernel

private def box17470_1_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram12_run16.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a98391729731958093109065))).map Grid.toRows)
private def box17470_1_gram12_run24 : Option (Grid 11) := box17470_1_gram12_run24Rows.map Grid.ofRows
private theorem box17470_1_gram12_run24_eq : (box17470_1_gram12_run16.bind (run row17470Orientation.signs 8 0x21966195926591a4a194a98391729731958093109065)) = box17470_1_gram12_run24 := by decide +kernel

private def box17470_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram12_run24.bind (run row17470Orientation.signs 3 0x219661959265))).map Grid.toRows)
private def box17470_1_gram12_run32 : Option (Grid 11) := box17470_1_gram12_run32Rows.map Grid.ofRows
private theorem box17470_1_gram12_run32_eq : (box17470_1_gram12_run24.bind (run row17470Orientation.signs 3 0x219661959265)) = box17470_1_gram12_run32 := by decide +kernel

private theorem box17470_1_gram12_run : box17470_1_gram11_left.bind (run row17470Orientation.signs 35 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a172617251729580613021309065607232707085a875a3758753) = box17470_1_gram12_run32 :=
  run_from_eq row17470Orientation.signs 8 27 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a172617251729580613021309065607232707085a875a3758753 box17470_1_gram12_run0_eq (run_from_eq row17470Orientation.signs 8 19 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a1726172517295806130 box17470_1_gram12_run8_eq (run_from_eq row17470Orientation.signs 8 11 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953 box17470_1_gram12_run16_eq (run_from_eq row17470Orientation.signs 8 3 0x21966195926591a4a194a98391729731958093109065 box17470_1_gram12_run24_eq (box17470_1_gram12_run32_eq))))

def box17470_1_gram12 : Tree 11 := .close 35 0x21966195926591a4a194a9839172973195809310906591a4a953903195809365906591a4a953958093659065a172617251729580613021309065607232707085a875a3758753
private theorem box17470_1_gram12_checked : box17470_1_gram12.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram12_run (by decide +kernel)

private def box17470_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053))).map Grid.toRows)
private def box17470_1_gram13_run0 : Option (Grid 11) := box17470_1_gram13_run0Rows.map Grid.ofRows
private theorem box17470_1_gram13_run0_eq : (box17470_1_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053)) = box17470_1_gram13_run0 := by decide +kernel

private theorem box17470_1_gram13_run : box17470_1_gram11_right.bind (run row17470Orientation.signs 4 0x6530638563756053) = box17470_1_gram13_run0 :=
  box17470_1_gram13_run0_eq

def box17470_1_gram13 : Tree 11 := .close 4 0x6530638563756053
private theorem box17470_1_gram13_checked : box17470_1_gram13.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram13_run (by decide +kernel)

def box17470_1_gram11 : Tree 11 := .split 0 0x0 3 5 (-68533308617625) box17470_1_gram12 box17470_1_gram13
private theorem box17470_1_gram11_checked : box17470_1_gram11.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram11_run box17470_1_gram11_left_eq box17470_1_gram11_right_eq box17470_1_gram12_checked box17470_1_gram13_checked

def box17470_1_gram9 : Tree 11 := .split 4 0x6072708563758753 0 5 (42798687954673) box17470_1_gram10 box17470_1_gram11
private theorem box17470_1_gram9_checked : box17470_1_gram9.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram9_run box17470_1_gram9_left_eq box17470_1_gram9_right_eq box17470_1_gram10_checked box17470_1_gram11_checked

def box17470_1_gram1 : Tree 11 := .split 4 0x8265906260528650 3 5 (-108695101577011) box17470_1_gram2 box17470_1_gram9
private theorem box17470_1_gram1_checked : box17470_1_gram1.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram1_run box17470_1_gram1_left_eq box17470_1_gram1_right_eq box17470_1_gram2_checked box17470_1_gram9_checked

private def box17470_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram0_right.bind (run row17470Orientation.signs 3 0x617290626052))).map Grid.toRows)
private def box17470_1_gram14_run0 : Option (Grid 11) := box17470_1_gram14_run0Rows.map Grid.ofRows
private theorem box17470_1_gram14_run0_eq : (box17470_1_gram0_right.bind (run row17470Orientation.signs 3 0x617290626052)) = box17470_1_gram14_run0 := by decide +kernel

private theorem box17470_1_gram14_run : box17470_1_gram0_right.bind (run row17470Orientation.signs 3 0x617290626052) = box17470_1_gram14_run0 :=
  box17470_1_gram14_run0_eq

private def box17470_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram14_run0 0 0 3 5 (-98440125892970) false).map Grid.toRows)
private def box17470_1_gram14_left : Option (Grid 11) := box17470_1_gram14_leftRows.map Grid.ofRows
private theorem box17470_1_gram14_left_eq : splitChild? row17470Orientation.signs box17470_1_gram14_run0 0 0 3 5 (-98440125892970) false = box17470_1_gram14_left := by decide +kernel

private def box17470_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram14_run0 0 0 3 5 (-98440125892970) true).map Grid.toRows)
private def box17470_1_gram14_right : Option (Grid 11) := box17470_1_gram14_rightRows.map Grid.ofRows
private theorem box17470_1_gram14_right_eq : splitChild? row17470Orientation.signs box17470_1_gram14_run0 0 0 3 5 (-98440125892970) true = box17470_1_gram14_right := by decide +kernel

private theorem box17470_1_gram15_run : box17470_1_gram14_left.bind (run row17470Orientation.signs 0 0x0) = box17470_1_gram14_left :=
  run_from_zero row17470Orientation.signs 0 box17470_1_gram14_left

private def box17470_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram14_left 0 0 0 5 (132276346246440) false).map Grid.toRows)
private def box17470_1_gram15_left : Option (Grid 11) := box17470_1_gram15_leftRows.map Grid.ofRows
private theorem box17470_1_gram15_left_eq : splitChild? row17470Orientation.signs box17470_1_gram14_left 0 0 0 5 (132276346246440) false = box17470_1_gram15_left := by decide +kernel

private def box17470_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram14_left 0 0 0 5 (132276346246440) true).map Grid.toRows)
private def box17470_1_gram15_right : Option (Grid 11) := box17470_1_gram15_rightRows.map Grid.ofRows
private theorem box17470_1_gram15_right_eq : splitChild? row17470Orientation.signs box17470_1_gram14_left 0 0 0 5 (132276346246440) true = box17470_1_gram15_right := by decide +kernel

private theorem box17470_1_gram16_run : box17470_1_gram15_left.bind (run row17470Orientation.signs 0 0x0) = box17470_1_gram15_left :=
  run_from_zero row17470Orientation.signs 0 box17470_1_gram15_left

private def box17470_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram15_left 0 0 3 5 (-133385483926656) false).map Grid.toRows)
private def box17470_1_gram16_left : Option (Grid 11) := box17470_1_gram16_leftRows.map Grid.ofRows
private theorem box17470_1_gram16_left_eq : splitChild? row17470Orientation.signs box17470_1_gram15_left 0 0 3 5 (-133385483926656) false = box17470_1_gram16_left := by decide +kernel

private def box17470_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram15_left 0 0 3 5 (-133385483926656) true).map Grid.toRows)
private def box17470_1_gram16_right : Option (Grid 11) := box17470_1_gram16_rightRows.map Grid.ofRows
private theorem box17470_1_gram16_right_eq : splitChild? row17470Orientation.signs box17470_1_gram15_left 0 0 3 5 (-133385483926656) true = box17470_1_gram16_right := by decide +kernel

private def box17470_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram16_left.bind (run row17470Orientation.signs 1 0x5130))).map Grid.toRows)
private def box17470_1_gram17_run0 : Option (Grid 11) := box17470_1_gram17_run0Rows.map Grid.ofRows
private theorem box17470_1_gram17_run0_eq : (box17470_1_gram16_left.bind (run row17470Orientation.signs 1 0x5130)) = box17470_1_gram17_run0 := by decide +kernel

private theorem box17470_1_gram17_run : box17470_1_gram16_left.bind (run row17470Orientation.signs 1 0x5130) = box17470_1_gram17_run0 :=
  box17470_1_gram17_run0_eq

def box17470_1_gram17 : Tree 11 := .close 1 0x5130
private theorem box17470_1_gram17_checked : box17470_1_gram17.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram17_run (by decide +kernel)

private def box17470_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram16_right.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a18380528270817021707085a875a3755183708381738753a053))).map Grid.toRows)
private def box17470_1_gram18_run0 : Option (Grid 11) := box17470_1_gram18_run0Rows.map Grid.ofRows
private theorem box17470_1_gram18_run0_eq : (box17470_1_gram16_right.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a18380528270817021707085a875a3755183708381738753a053)) = box17470_1_gram18_run0 := by decide +kernel

private def box17470_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram18_run0.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a1838052827081702170))).map Grid.toRows)
private def box17470_1_gram18_run8 : Option (Grid 11) := box17470_1_gram18_run8Rows.map Grid.ofRows
private theorem box17470_1_gram18_run8_eq : (box17470_1_gram18_run0.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a1838052827081702170)) = box17470_1_gram18_run8 := by decide +kernel

private def box17470_1_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram18_run8.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a49062904161726072))).map Grid.toRows)
private def box17470_1_gram18_run16 : Option (Grid 11) := box17470_1_gram18_run16Rows.map Grid.ofRows
private theorem box17470_1_gram18_run16_eq : (box17470_1_gram18_run8.bind (run row17470Orientation.signs 8 0x97319721932193103210219691a4a980615051a49062904161726072)) = box17470_1_gram18_run16 := by decide +kernel

private def box17470_1_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram18_run16.bind (run row17470Orientation.signs 6 0x973197219321931032102196))).map Grid.toRows)
private def box17470_1_gram18_run24 : Option (Grid 11) := box17470_1_gram18_run24Rows.map Grid.ofRows
private theorem box17470_1_gram18_run24_eq : (box17470_1_gram18_run16.bind (run row17470Orientation.signs 6 0x973197219321931032102196)) = box17470_1_gram18_run24 := by decide +kernel

private theorem box17470_1_gram18_run : box17470_1_gram16_right.bind (run row17470Orientation.signs 30 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a18380528270817021707085a875a3755183708381738753a053) = box17470_1_gram18_run24 :=
  run_from_eq row17470Orientation.signs 8 22 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a18380528270817021707085a875a3755183708381738753a053 box17470_1_gram18_run0_eq (run_from_eq row17470Orientation.signs 8 14 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a1838052827081702170 box17470_1_gram18_run8_eq (run_from_eq row17470Orientation.signs 8 6 0x97319721932193103210219691a4a980615051a49062904161726072 box17470_1_gram18_run16_eq (box17470_1_gram18_run24_eq)))

def box17470_1_gram18 : Tree 11 := .close 30 0x97319721932193103210219691a4a980615051a4906290416172607240a1612091a4a18380528270817021707085a875a3755183708381738753a053
private theorem box17470_1_gram18_checked : box17470_1_gram18.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram18_run (by decide +kernel)

def box17470_1_gram16 : Tree 11 := .split 0 0x0 3 5 (-133385483926656) box17470_1_gram17 box17470_1_gram18
private theorem box17470_1_gram16_checked : box17470_1_gram16.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram16_run box17470_1_gram16_left_eq box17470_1_gram16_right_eq box17470_1_gram17_checked box17470_1_gram18_checked

private def box17470_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram15_right.bind (run row17470Orientation.signs 1 0x5130))).map Grid.toRows)
private def box17470_1_gram19_run0 : Option (Grid 11) := box17470_1_gram19_run0Rows.map Grid.ofRows
private theorem box17470_1_gram19_run0_eq : (box17470_1_gram15_right.bind (run row17470Orientation.signs 1 0x5130)) = box17470_1_gram19_run0 := by decide +kernel

private theorem box17470_1_gram19_run : box17470_1_gram15_right.bind (run row17470Orientation.signs 1 0x5130) = box17470_1_gram19_run0 :=
  box17470_1_gram19_run0_eq

def box17470_1_gram19 : Tree 11 := .close 1 0x5130
private theorem box17470_1_gram19_checked : box17470_1_gram19.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram19_run (by decide +kernel)

def box17470_1_gram15 : Tree 11 := .split 0 0x0 0 5 (132276346246440) box17470_1_gram16 box17470_1_gram19
private theorem box17470_1_gram15_checked : box17470_1_gram15.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram15_run box17470_1_gram15_left_eq box17470_1_gram15_right_eq box17470_1_gram16_checked box17470_1_gram19_checked

private def box17470_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram14_right.bind (run row17470Orientation.signs 1 0x8753))).map Grid.toRows)
private def box17470_1_gram20_run0 : Option (Grid 11) := box17470_1_gram20_run0Rows.map Grid.ofRows
private theorem box17470_1_gram20_run0_eq : (box17470_1_gram14_right.bind (run row17470Orientation.signs 1 0x8753)) = box17470_1_gram20_run0 := by decide +kernel

private theorem box17470_1_gram20_run : box17470_1_gram14_right.bind (run row17470Orientation.signs 1 0x8753) = box17470_1_gram20_run0 :=
  box17470_1_gram20_run0_eq

private def box17470_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram20_run0 0 0 0 5 (144317872026452) false).map Grid.toRows)
private def box17470_1_gram20_left : Option (Grid 11) := box17470_1_gram20_leftRows.map Grid.ofRows
private theorem box17470_1_gram20_left_eq : splitChild? row17470Orientation.signs box17470_1_gram20_run0 0 0 0 5 (144317872026452) false = box17470_1_gram20_left := by decide +kernel

private def box17470_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram20_run0 0 0 0 5 (144317872026452) true).map Grid.toRows)
private def box17470_1_gram20_right : Option (Grid 11) := box17470_1_gram20_rightRows.map Grid.ofRows
private theorem box17470_1_gram20_right_eq : splitChild? row17470Orientation.signs box17470_1_gram20_run0 0 0 0 5 (144317872026452) true = box17470_1_gram20_right := by decide +kernel

private def box17470_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram20_left.bind (run row17470Orientation.signs 5 0x3210217090657065a052))).map Grid.toRows)
private def box17470_1_gram21_run0 : Option (Grid 11) := box17470_1_gram21_run0Rows.map Grid.ofRows
private theorem box17470_1_gram21_run0_eq : (box17470_1_gram20_left.bind (run row17470Orientation.signs 5 0x3210217090657065a052)) = box17470_1_gram21_run0 := by decide +kernel

private theorem box17470_1_gram21_run : box17470_1_gram20_left.bind (run row17470Orientation.signs 5 0x3210217090657065a052) = box17470_1_gram21_run0 :=
  box17470_1_gram21_run0_eq

private def box17470_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram21_run0 0 0 3 5 (-60376432492325) false).map Grid.toRows)
private def box17470_1_gram21_left : Option (Grid 11) := box17470_1_gram21_leftRows.map Grid.ofRows
private theorem box17470_1_gram21_left_eq : splitChild? row17470Orientation.signs box17470_1_gram21_run0 0 0 3 5 (-60376432492325) false = box17470_1_gram21_left := by decide +kernel

private def box17470_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram21_run0 0 0 3 5 (-60376432492325) true).map Grid.toRows)
private def box17470_1_gram21_right : Option (Grid 11) := box17470_1_gram21_rightRows.map Grid.ofRows
private theorem box17470_1_gram21_right_eq : splitChild? row17470Orientation.signs box17470_1_gram21_run0 0 0 3 5 (-60376432492325) true = box17470_1_gram21_right := by decide +kernel

private def box17470_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753))).map Grid.toRows)
private def box17470_1_gram22_run0 : Option (Grid 11) := box17470_1_gram22_run0Rows.map Grid.ofRows
private theorem box17470_1_gram22_run0_eq : (box17470_1_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753)) = box17470_1_gram22_run0 := by decide +kernel

private theorem box17470_1_gram22_run : box17470_1_gram21_left.bind (run row17470Orientation.signs 3 0xa875a3758753) = box17470_1_gram22_run0 :=
  box17470_1_gram22_run0_eq

private def box17470_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram22_run0 0 0 0 5 (118938076008507) false).map Grid.toRows)
private def box17470_1_gram22_left : Option (Grid 11) := box17470_1_gram22_leftRows.map Grid.ofRows
private theorem box17470_1_gram22_left_eq : splitChild? row17470Orientation.signs box17470_1_gram22_run0 0 0 0 5 (118938076008507) false = box17470_1_gram22_left := by decide +kernel

private def box17470_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17470Orientation.signs box17470_1_gram22_run0 0 0 0 5 (118938076008507) true).map Grid.toRows)
private def box17470_1_gram22_right : Option (Grid 11) := box17470_1_gram22_rightRows.map Grid.ofRows
private theorem box17470_1_gram22_right_eq : splitChild? row17470Orientation.signs box17470_1_gram22_run0 0 0 0 5 (118938076008507) true = box17470_1_gram22_right := by decide +kernel

private def box17470_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram22_left.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083607270a57085a0839062805260528250))).map Grid.toRows)
private def box17470_1_gram23_run0 : Option (Grid 11) := box17470_1_gram23_run0Rows.map Grid.ofRows
private theorem box17470_1_gram23_run0_eq : (box17470_1_gram22_left.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083607270a57085a0839062805260528250)) = box17470_1_gram23_run0 := by decide +kernel

private def box17470_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram23_run0.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083))).map Grid.toRows)
private def box17470_1_gram23_run8 : Option (Grid 11) := box17470_1_gram23_run8Rows.map Grid.ofRows
private theorem box17470_1_gram23_run8_eq : (box17470_1_gram23_run0.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083)) = box17470_1_gram23_run8 := by decide +kernel

private def box17470_1_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram23_run8.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4))).map Grid.toRows)
private def box17470_1_gram23_run16 : Option (Grid 11) := box17470_1_gram23_run16Rows.map Grid.ofRows
private theorem box17470_1_gram23_run16_eq : (box17470_1_gram23_run8.bind (run row17470Orientation.signs 8 0xa9434391a9809380913093a890629271a94191a49172a941978091a4)) = box17470_1_gram23_run16 := by decide +kernel

private def box17470_1_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram23_run16.bind (run row17470Orientation.signs 6 0xa9434391a9809380913093a8))).map Grid.toRows)
private def box17470_1_gram23_run24 : Option (Grid 11) := box17470_1_gram23_run24Rows.map Grid.ofRows
private theorem box17470_1_gram23_run24_eq : (box17470_1_gram23_run16.bind (run row17470Orientation.signs 6 0xa9434391a9809380913093a8)) = box17470_1_gram23_run24 := by decide +kernel

private theorem box17470_1_gram23_run : box17470_1_gram22_left.bind (run row17470Orientation.signs 30 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083607270a57085a0839062805260528250) = box17470_1_gram23_run24 :=
  run_from_eq row17470Orientation.signs 8 22 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083607270a57085a0839062805260528250 box17470_1_gram23_run0_eq (run_from_eq row17470Orientation.signs 8 14 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083 box17470_1_gram23_run8_eq (run_from_eq row17470Orientation.signs 8 6 0xa9434391a9809380913093a890629271a94191a49172a941978091a4 box17470_1_gram23_run16_eq (box17470_1_gram23_run24_eq)))

def box17470_1_gram23 : Tree 11 := .close 30 0xa9434391a9809380913093a890629271a94191a49172a941978091a4a1839172906297808170217090657083607270a57085a0839062805260528250
private theorem box17470_1_gram23_checked : box17470_1_gram23.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box17470_1_gram23_run (by decide +kernel)

private def box17470_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram22_right.bind (run row17470Orientation.signs 8 0x9031938093a891a490629271a94191a4a1839172978081702170706590626052))).map Grid.toRows)
private def box17470_1_gram24_run0 : Option (Grid 11) := box17470_1_gram24_run0Rows.map Grid.ofRows
private theorem box17470_1_gram24_run0_eq : (box17470_1_gram22_right.bind (run row17470Orientation.signs 8 0x9031938093a891a490629271a94191a4a1839172978081702170706590626052)) = box17470_1_gram24_run0 := by decide +kernel

private def box17470_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram24_run0.bind (run row17470Orientation.signs 8 0x9031938093a891a490629271a94191a4))).map Grid.toRows)
private def box17470_1_gram24_run8 : Option (Grid 11) := box17470_1_gram24_run8Rows.map Grid.ofRows
private theorem box17470_1_gram24_run8_eq : (box17470_1_gram24_run0.bind (run row17470Orientation.signs 8 0x9031938093a891a490629271a94191a4)) = box17470_1_gram24_run8 := by decide +kernel

private theorem box17470_1_gram24_run : box17470_1_gram22_right.bind (run row17470Orientation.signs 16 0x9031938093a891a490629271a94191a4a1839172978081702170706590626052) = box17470_1_gram24_run8 :=
  run_from_eq row17470Orientation.signs 8 8 0x9031938093a891a490629271a94191a4a1839172978081702170706590626052 box17470_1_gram24_run0_eq (box17470_1_gram24_run8_eq)

def box17470_1_gram24 : Tree 11 := .close 16 0x9031938093a891a490629271a94191a4a1839172978081702170706590626052
private theorem box17470_1_gram24_checked : box17470_1_gram24.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram24_run (by decide +kernel)

def box17470_1_gram22 : Tree 11 := .split 3 0xa875a3758753 0 5 (118938076008507) box17470_1_gram23 box17470_1_gram24
private theorem box17470_1_gram22_checked : box17470_1_gram22.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram22_run box17470_1_gram22_left_eq box17470_1_gram22_right_eq box17470_1_gram23_checked box17470_1_gram24_checked

private def box17470_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram21_right.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a17291725172906292719780213053a8a875637532758753a253))).map Grid.toRows)
private def box17470_1_gram25_run0 : Option (Grid 11) := box17470_1_gram25_run0Rows.map Grid.ofRows
private theorem box17470_1_gram25_run0_eq : (box17470_1_gram21_right.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a17291725172906292719780213053a8a875637532758753a253)) = box17470_1_gram25_run0 := by decide +kernel

private def box17470_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram25_run0.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a1729172517290629271))).map Grid.toRows)
private def box17470_1_gram25_run8 : Option (Grid 11) := box17470_1_gram25_run8Rows.map Grid.ofRows
private theorem box17470_1_gram25_run8_eq : (box17470_1_gram25_run0.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a1729172517290629271)) = box17470_1_gram25_run8 := by decide +kernel

private def box17470_1_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram25_run8.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194))).map Grid.toRows)
private def box17470_1_gram25_run16 : Option (Grid 11) := box17470_1_gram25_run16Rows.map Grid.ofRows
private theorem box17470_1_gram25_run16_eq : (box17470_1_gram25_run8.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194)) = box17470_1_gram25_run16 := by decide +kernel

private def box17470_1_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram25_run16.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130))).map Grid.toRows)
private def box17470_1_gram25_run24 : Option (Grid 11) := box17470_1_gram25_run24Rows.map Grid.ofRows
private theorem box17470_1_gram25_run24_eq : (box17470_1_gram25_run16.bind (run row17470Orientation.signs 8 0x54a35493957397a293a2a97254a14391a941972197802130)) = box17470_1_gram25_run24 := by decide +kernel

private def box17470_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram25_run24.bind (run row17470Orientation.signs 4 0x54a35493957397a2))).map Grid.toRows)
private def box17470_1_gram25_run32 : Option (Grid 11) := box17470_1_gram25_run32Rows.map Grid.ofRows
private theorem box17470_1_gram25_run32_eq : (box17470_1_gram25_run24.bind (run row17470Orientation.signs 4 0x54a35493957397a2)) = box17470_1_gram25_run32 := by decide +kernel

private theorem box17470_1_gram25_run : box17470_1_gram21_right.bind (run row17470Orientation.signs 36 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a17291725172906292719780213053a8a875637532758753a253) = box17470_1_gram25_run32 :=
  run_from_eq row17470Orientation.signs 8 28 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a17291725172906292719780213053a8a875637532758753a253 box17470_1_gram25_run0_eq (run_from_eq row17470Orientation.signs 8 20 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a1729172517290629271 box17470_1_gram25_run8_eq (run_from_eq row17470Orientation.signs 8 12 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194 box17470_1_gram25_run16_eq (run_from_eq row17470Orientation.signs 8 4 0x54a35493957397a293a2a97254a14391a941972197802130 box17470_1_gram25_run24_eq (box17470_1_gram25_run32_eq))))

def box17470_1_gram25 : Tree 11 := .close 36 0x54a35493957397a293a2a97254a14391a941972197802130321090866085a375936591a451a4a194867370638753a17291725172906292719780213053a8a875637532758753a253
private theorem box17470_1_gram25_checked : box17470_1_gram25.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram25_run (by decide +kernel)

def box17470_1_gram21 : Tree 11 := .split 5 0x3210217090657065a052 3 5 (-60376432492325) box17470_1_gram22 box17470_1_gram25
private theorem box17470_1_gram21_checked : box17470_1_gram21.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box17470_1_gram21_run box17470_1_gram21_left_eq box17470_1_gram21_right_eq box17470_1_gram22_checked box17470_1_gram25_checked

private def box17470_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram20_right.bind (run row17470Orientation.signs 8 0xa194a983a18391629271978093808170617021706130706590626052))).map Grid.toRows)
private def box17470_1_gram26_run0 : Option (Grid 11) := box17470_1_gram26_run0Rows.map Grid.ofRows
private theorem box17470_1_gram26_run0_eq : (box17470_1_gram20_right.bind (run row17470Orientation.signs 8 0xa194a983a18391629271978093808170617021706130706590626052)) = box17470_1_gram26_run0 := by decide +kernel

private def box17470_1_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17470_1_gram26_run0.bind (run row17470Orientation.signs 6 0xa194a983a183916292719780))).map Grid.toRows)
private def box17470_1_gram26_run8 : Option (Grid 11) := box17470_1_gram26_run8Rows.map Grid.ofRows
private theorem box17470_1_gram26_run8_eq : (box17470_1_gram26_run0.bind (run row17470Orientation.signs 6 0xa194a983a183916292719780)) = box17470_1_gram26_run8 := by decide +kernel

private theorem box17470_1_gram26_run : box17470_1_gram20_right.bind (run row17470Orientation.signs 14 0xa194a983a18391629271978093808170617021706130706590626052) = box17470_1_gram26_run8 :=
  run_from_eq row17470Orientation.signs 8 6 0xa194a983a18391629271978093808170617021706130706590626052 box17470_1_gram26_run0_eq (box17470_1_gram26_run8_eq)

def box17470_1_gram26 : Tree 11 := .close 14 0xa194a983a18391629271978093808170617021706130706590626052
private theorem box17470_1_gram26_checked : box17470_1_gram26.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box17470_1_gram26_run (by decide +kernel)

def box17470_1_gram20 : Tree 11 := .split 1 0x8753 0 5 (144317872026452) box17470_1_gram21 box17470_1_gram26
private theorem box17470_1_gram20_checked : box17470_1_gram20.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram20_run box17470_1_gram20_left_eq box17470_1_gram20_right_eq box17470_1_gram21_checked box17470_1_gram26_checked

def box17470_1_gram14 : Tree 11 := .split 3 0x617290626052 3 5 (-98440125892970) box17470_1_gram15 box17470_1_gram20
private theorem box17470_1_gram14_checked : box17470_1_gram14.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17470_1_gram14_run box17470_1_gram14_left_eq box17470_1_gram14_right_eq box17470_1_gram15_checked box17470_1_gram20_checked

def box17470_1_gram0 : Tree 11 := .split 8 0x53a8a275926582656072956270622130 0 5 (93558279990563) box17470_1_gram1 box17470_1_gram14
private theorem box17470_1_gram0_checked : box17470_1_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_1_start = true :=
  Tree.checkToFrom_split_eq box17470_1_gram0_run box17470_1_gram0_left_eq box17470_1_gram0_right_eq box17470_1_gram1_checked box17470_1_gram14_checked

def box17470_1 : CoherenceTree 11 := .box box17470_1_gram0

theorem box17470_1_checked : box17470_1.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17470Pattern) (s := row17470Orientation.signs) (cuts := row17470Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box17470_1_gram0)
    box17470_1_start_eq box17470_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
