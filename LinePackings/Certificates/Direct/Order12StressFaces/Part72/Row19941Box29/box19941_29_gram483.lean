module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram483_run : box19941_29_gram482_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram482_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram482_left

private def box19941_29_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_left 0 0 3 11 (-78466446923257) false).map Grid.toRows)
private def box19941_29_gram483_left : Option (Grid 12) := box19941_29_gram483_leftRows.map Grid.ofRows
private theorem box19941_29_gram483_left_eq : splitChild? row19941Orientation.signs box19941_29_gram482_left 0 0 3 11 (-78466446923257) false = box19941_29_gram483_left := by decide +kernel

private def box19941_29_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_left 0 0 3 11 (-78466446923257) true).map Grid.toRows)
private def box19941_29_gram483_right : Option (Grid 12) := box19941_29_gram483_rightRows.map Grid.ofRows
private theorem box19941_29_gram483_right_eq : splitChild? row19941Orientation.signs box19941_29_gram482_left 0 0 3 11 (-78466446923257) true = box19941_29_gram483_right := by decide +kernel

private theorem box19941_29_gram484_run : box19941_29_gram483_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram483_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram483_left

private def box19941_29_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram483_left 0 0 4 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram484_left : Option (Grid 12) := box19941_29_gram484_leftRows.map Grid.ofRows
private theorem box19941_29_gram484_left_eq : splitChild? row19941Orientation.signs box19941_29_gram483_left 0 0 4 11 (74327698933506) false = box19941_29_gram484_left := by decide +kernel

private def box19941_29_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram483_left 0 0 4 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram484_right : Option (Grid 12) := box19941_29_gram484_rightRows.map Grid.ofRows
private theorem box19941_29_gram484_right_eq : splitChild? row19941Orientation.signs box19941_29_gram483_left 0 0 4 11 (74327698933506) true = box19941_29_gram484_right := by decide +kernel

private def box19941_29_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram484_left.bind (run row19941Orientation.signs 2 0x423143b1))).map Grid.toRows)
private def box19941_29_gram485_run0 : Option (Grid 12) := box19941_29_gram485_run0Rows.map Grid.ofRows
private theorem box19941_29_gram485_run0_eq : (box19941_29_gram484_left.bind (run row19941Orientation.signs 2 0x423143b1)) = box19941_29_gram485_run0 := by decide +kernel

private theorem box19941_29_gram485_run : box19941_29_gram484_left.bind (run row19941Orientation.signs 2 0x423143b1) = box19941_29_gram485_run0 :=
  box19941_29_gram485_run0_eq

private def box19941_29_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram485_run0 0 0 1 11 (150008876058493) false).map Grid.toRows)
private def box19941_29_gram485_left : Option (Grid 12) := box19941_29_gram485_leftRows.map Grid.ofRows
private theorem box19941_29_gram485_left_eq : splitChild? row19941Orientation.signs box19941_29_gram485_run0 0 0 1 11 (150008876058493) false = box19941_29_gram485_left := by decide +kernel

private def box19941_29_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram485_run0 0 0 1 11 (150008876058493) true).map Grid.toRows)
private def box19941_29_gram485_right : Option (Grid 12) := box19941_29_gram485_rightRows.map Grid.ofRows
private theorem box19941_29_gram485_right_eq : splitChild? row19941Orientation.signs box19941_29_gram485_run0 0 0 1 11 (150008876058493) true = box19941_29_gram485_right := by decide +kernel

private def box19941_29_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram485_left.bind (run row19941Orientation.signs 8 0x618381b3a243a04343b1b251b051b341))).map Grid.toRows)
private def box19941_29_gram486_run0 : Option (Grid 12) := box19941_29_gram486_run0Rows.map Grid.ofRows
private theorem box19941_29_gram486_run0_eq : (box19941_29_gram485_left.bind (run row19941Orientation.signs 8 0x618381b3a243a04343b1b251b051b341)) = box19941_29_gram486_run0 := by decide +kernel

private theorem box19941_29_gram486_run : box19941_29_gram485_left.bind (run row19941Orientation.signs 8 0x618381b3a243a04343b1b251b051b341) = box19941_29_gram486_run0 :=
  box19941_29_gram486_run0_eq

private def box19941_29_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram486_run0 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram486_left : Option (Grid 12) := box19941_29_gram486_leftRows.map Grid.ofRows
private theorem box19941_29_gram486_left_eq : splitChild? row19941Orientation.signs box19941_29_gram486_run0 0 0 4 11 (51827411798673) false = box19941_29_gram486_left := by decide +kernel

private def box19941_29_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram486_run0 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram486_right : Option (Grid 12) := box19941_29_gram486_rightRows.map Grid.ofRows
private theorem box19941_29_gram486_right_eq : splitChild? row19941Orientation.signs box19941_29_gram486_run0 0 0 4 11 (51827411798673) true = box19941_29_gram486_right := by decide +kernel

private def box19941_29_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram486_left.bind (run row19941Orientation.signs 2 0xb3a443b1))).map Grid.toRows)
private def box19941_29_gram487_run0 : Option (Grid 12) := box19941_29_gram487_run0Rows.map Grid.ofRows
private theorem box19941_29_gram487_run0_eq : (box19941_29_gram486_left.bind (run row19941Orientation.signs 2 0xb3a443b1)) = box19941_29_gram487_run0 := by decide +kernel

private theorem box19941_29_gram487_run : box19941_29_gram486_left.bind (run row19941Orientation.signs 2 0xb3a443b1) = box19941_29_gram487_run0 :=
  box19941_29_gram487_run0_eq

def box19941_29_gram487 : Tree 12 := .close 2 0xb3a443b1
private theorem box19941_29_gram487_checked : box19941_29_gram487.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram486_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram487_run (by decide +kernel)

private def box19941_29_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram486_right.bind (run row19941Orientation.signs 32 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052a63265326381b341b041a0314031612043ba63a750b4a8b3a2b3a1b381b3a0b3a673b253a25360526381b341a341b0415041a531403143baa1b481b354b1b341))).map Grid.toRows)
private def box19941_29_gram488_run0 : Option (Grid 12) := box19941_29_gram488_run0Rows.map Grid.ofRows
private theorem box19941_29_gram488_run0_eq : (box19941_29_gram486_right.bind (run row19941Orientation.signs 32 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052a63265326381b341b041a0314031612043ba63a750b4a8b3a2b3a1b381b3a0b3a673b253a25360526381b341a341b0415041a531403143baa1b481b354b1b341)) = box19941_29_gram488_run0 := by decide +kernel

private def box19941_29_gram488_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram488_run0.bind (run row19941Orientation.signs 31 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052))).map Grid.toRows)
private def box19941_29_gram488_run32 : Option (Grid 12) := box19941_29_gram488_run32Rows.map Grid.ofRows
private theorem box19941_29_gram488_run32_eq : (box19941_29_gram488_run0.bind (run row19941Orientation.signs 31 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052)) = box19941_29_gram488_run32 := by decide +kernel

private theorem box19941_29_gram488_run : box19941_29_gram486_right.bind (run row19941Orientation.signs 63 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052a63265326381b341b041a0314031612043ba63a750b4a8b3a2b3a1b381b3a0b3a673b253a25360526381b341a341b0415041a531403143baa1b481b354b1b341) = box19941_29_gram488_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052a63265326381b341b041a0314031612043ba63a750b4a8b3a2b3a1b381b3a0b3a673b253a25360526381b341a341b0415041a531403143baa1b481b354b1b341 box19941_29_gram488_run0_eq (box19941_29_gram488_run32_eq)

def box19941_29_gram488 : Tree 12 := .close 63 0xa36263a0a63063b860b4a2536052b63265326381b341a031403164b0618043bab6a786a750b4a8b387b3a5b3a1b381b3a0b3b7a387a380a36183b2536052a63265326381b341b041a0314031612043ba63a750b4a8b3a2b3a1b381b3a0b3a673b253a25360526381b341a341b0415041a531403143baa1b481b354b1b341
private theorem box19941_29_gram488_checked : box19941_29_gram488.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram486_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram488_run (by decide +kernel)

def box19941_29_gram486 : Tree 12 := .split 8 0x618381b3a243a04343b1b251b051b341 4 11 (51827411798673) box19941_29_gram487 box19941_29_gram488
private theorem box19941_29_gram486_checked : box19941_29_gram486.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram485_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram486_run box19941_29_gram486_left_eq box19941_29_gram486_right_eq box19941_29_gram487_checked box19941_29_gram488_checked

private def box19941_29_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram485_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram489_run0 : Option (Grid 12) := box19941_29_gram489_run0Rows.map Grid.ofRows
private theorem box19941_29_gram489_run0_eq : (box19941_29_gram485_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram489_run0 := by decide +kernel

private theorem box19941_29_gram489_run : box19941_29_gram485_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram489_run0 :=
  box19941_29_gram489_run0_eq

def box19941_29_gram489 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram489_checked : box19941_29_gram489.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram485_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram489_run (by decide +kernel)

def box19941_29_gram485 : Tree 12 := .split 2 0x423143b1 1 11 (150008876058493) box19941_29_gram486 box19941_29_gram489
private theorem box19941_29_gram485_checked : box19941_29_gram485.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram484_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram485_run box19941_29_gram485_left_eq box19941_29_gram485_right_eq box19941_29_gram486_checked box19941_29_gram489_checked

private def box19941_29_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram484_right.bind (run row19941Orientation.signs 14 0x61836571435181b3618354b1b34181b3b153b34143b1b251b153b341))).map Grid.toRows)
private def box19941_29_gram490_run0 : Option (Grid 12) := box19941_29_gram490_run0Rows.map Grid.ofRows
private theorem box19941_29_gram490_run0_eq : (box19941_29_gram484_right.bind (run row19941Orientation.signs 14 0x61836571435181b3618354b1b34181b3b153b34143b1b251b153b341)) = box19941_29_gram490_run0 := by decide +kernel

private theorem box19941_29_gram490_run : box19941_29_gram484_right.bind (run row19941Orientation.signs 14 0x61836571435181b3618354b1b34181b3b153b34143b1b251b153b341) = box19941_29_gram490_run0 :=
  box19941_29_gram490_run0_eq

private def box19941_29_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram490_run0 0 0 1 11 (148429646392231) false).map Grid.toRows)
private def box19941_29_gram490_left : Option (Grid 12) := box19941_29_gram490_leftRows.map Grid.ofRows
private theorem box19941_29_gram490_left_eq : splitChild? row19941Orientation.signs box19941_29_gram490_run0 0 0 1 11 (148429646392231) false = box19941_29_gram490_left := by decide +kernel

private def box19941_29_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram490_run0 0 0 1 11 (148429646392231) true).map Grid.toRows)
private def box19941_29_gram490_right : Option (Grid 12) := box19941_29_gram490_rightRows.map Grid.ofRows
private theorem box19941_29_gram490_right_eq : splitChild? row19941Orientation.signs box19941_29_gram490_run0 0 0 1 11 (148429646392231) true = box19941_29_gram490_right := by decide +kernel

private def box19941_29_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram490_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b653653263b8b6a7b6326381b67187b381b36183a653b253615265326381b341a5b381b36152653263814351b341a3b7a5b481b354b143b1b051b341b731))).map Grid.toRows)
private def box19941_29_gram491_run0 : Option (Grid 12) := box19941_29_gram491_run0Rows.map Grid.ofRows
private theorem box19941_29_gram491_run0_eq : (box19941_29_gram490_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b653653263b8b6a7b6326381b67187b381b36183a653b253615265326381b341a5b381b36152653263814351b341a3b7a5b481b354b143b1b051b341b731)) = box19941_29_gram491_run0 := by decide +kernel

private def box19941_29_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram491_run0.bind (run row19941Orientation.signs 23 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7))).map Grid.toRows)
private def box19941_29_gram491_run32 : Option (Grid 12) := box19941_29_gram491_run32Rows.map Grid.ofRows
private theorem box19941_29_gram491_run32_eq : (box19941_29_gram491_run0.bind (run row19941Orientation.signs 23 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7)) = box19941_29_gram491_run32 := by decide +kernel

private theorem box19941_29_gram491_run : box19941_29_gram490_left.bind (run row19941Orientation.signs 55 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b653653263b8b6a7b6326381b67187b381b36183a653b253615265326381b341a5b381b36152653263814351b341a3b7a5b481b354b143b1b051b341b731) = box19941_29_gram491_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b653653263b8b6a7b6326381b67187b381b36183a653b253615265326381b341a5b381b36152653263814351b341a3b7a5b481b354b143b1b051b341b731 box19941_29_gram491_run0_eq (box19941_29_gram491_run32_eq)

private def box19941_29_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram491_run32 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram491_left : Option (Grid 12) := box19941_29_gram491_leftRows.map Grid.ofRows
private theorem box19941_29_gram491_left_eq : splitChild? row19941Orientation.signs box19941_29_gram491_run32 0 0 4 11 (96827986068339) false = box19941_29_gram491_left := by decide +kernel

private def box19941_29_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram491_run32 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram491_right : Option (Grid 12) := box19941_29_gram491_rightRows.map Grid.ofRows
private theorem box19941_29_gram491_right_eq : splitChild? row19941Orientation.signs box19941_29_gram491_run32 0 0 4 11 (96827986068339) true = box19941_29_gram491_right := by decide +kernel

private def box19941_29_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram491_left.bind (run row19941Orientation.signs 20 0xb3a663a5a365a6b3a5b3b6536532b34143ba63b8a365a6b3a5b3a563b653b341a34143baa1b443b1))).map Grid.toRows)
private def box19941_29_gram492_run0 : Option (Grid 12) := box19941_29_gram492_run0Rows.map Grid.ofRows
private theorem box19941_29_gram492_run0_eq : (box19941_29_gram491_left.bind (run row19941Orientation.signs 20 0xb3a663a5a365a6b3a5b3b6536532b34143ba63b8a365a6b3a5b3a563b653b341a34143baa1b443b1)) = box19941_29_gram492_run0 := by decide +kernel

private theorem box19941_29_gram492_run : box19941_29_gram491_left.bind (run row19941Orientation.signs 20 0xb3a663a5a365a6b3a5b3b6536532b34143ba63b8a365a6b3a5b3a563b653b341a34143baa1b443b1) = box19941_29_gram492_run0 :=
  box19941_29_gram492_run0_eq

def box19941_29_gram492 : Tree 12 := .close 20 0xb3a663a5a365a6b3a5b3b6536532b34143ba63b8a365a6b3a5b3a563b653b341a34143baa1b443b1
private theorem box19941_29_gram492_checked : box19941_29_gram492.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram491_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram492_run (by decide +kernel)

private def box19941_29_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram491_right.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba93b863b8a3b761b561b49174a6b3b263b653653264b19781b34163b861b561b491a4b974a97460b3b653653264b1435174ba63b861b5a9b4a1b4b653653254b1))).map Grid.toRows)
private def box19941_29_gram493_run0 : Option (Grid 12) := box19941_29_gram493_run0Rows.map Grid.ofRows
private theorem box19941_29_gram493_run0_eq : (box19941_29_gram491_right.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba93b863b8a3b761b561b49174a6b3b263b653653264b19781b34163b861b561b491a4b974a97460b3b653653264b1435174ba63b861b5a9b4a1b4b653653254b1)) = box19941_29_gram493_run0 := by decide +kernel

private def box19941_29_gram493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram493_run0.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba))).map Grid.toRows)
private def box19941_29_gram493_run32 : Option (Grid 12) := box19941_29_gram493_run32Rows.map Grid.ofRows
private theorem box19941_29_gram493_run32_eq : (box19941_29_gram493_run0.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba)) = box19941_29_gram493_run32 := by decide +kernel

private def box19941_29_gram493_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram493_run32.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263))).map Grid.toRows)
private def box19941_29_gram493_run64 : Option (Grid 12) := box19941_29_gram493_run64Rows.map Grid.ofRows
private theorem box19941_29_gram493_run64_eq : (box19941_29_gram493_run32.bind (run row19941Orientation.signs 32 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263)) = box19941_29_gram493_run64 := by decide +kernel

private def box19941_29_gram493_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram493_run64.bind (run row19941Orientation.signs 26 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b12130321064972196))).map Grid.toRows)
private def box19941_29_gram493_run96 : Option (Grid 12) := box19941_29_gram493_run96Rows.map Grid.ofRows
private theorem box19941_29_gram493_run96_eq : (box19941_29_gram493_run64.bind (run row19941Orientation.signs 26 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b12130321064972196)) = box19941_29_gram493_run96 := by decide +kernel

private theorem box19941_29_gram493_run : box19941_29_gram491_right.bind (run row19941Orientation.signs 122 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba93b863b8a3b761b561b49174a6b3b263b653653264b19781b34163b861b561b491a4b974a97460b3b653653264b1435174ba63b861b5a9b4a1b4b653653254b1) = box19941_29_gram493_run96 :=
  run_from_eq row19941Orientation.signs 32 90 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba93b863b8a3b761b561b49174a6b3b263b653653264b19781b34163b861b561b491a4b974a97460b3b653653264b1435174ba63b861b5a9b4a1b4b653653254b1 box19941_29_gram493_run0_eq (run_from_eq row19941Orientation.signs 32 58 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba box19941_29_gram493_run32_eq (run_from_eq row19941Orientation.signs 32 26 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263 box19941_29_gram493_run64_eq (box19941_29_gram493_run96_eq)))

def box19941_29_gram493 : Tree 12 := .close 122 0x32a6a3b563a5a5b3a2b3a563b2535362a6326532321063b8a296219661b561b4a2b3b653b2535362653264b1213032106497219661b561b49174653297402130321063b86497219661b561b470949074b6539062605265329761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b8219661b561b460b49174907492b3a263b6539062653264b192b19081937197619041b031403143ba93b863b8a3b761b561b49174a6b3b263b653653264b19781b34163b861b561b491a4b974a97460b3b653653264b1435174ba63b861b5a9b4a1b4b653653254b1
private theorem box19941_29_gram493_checked : box19941_29_gram493.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram491_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram493_run (by decide +kernel)

def box19941_29_gram491 : Tree 12 := .split 55 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b653653263b8b6a7b6326381b67187b381b36183a653b253615265326381b341a5b381b36152653263814351b341a3b7a5b481b354b143b1b051b341b731 4 11 (96827986068339) box19941_29_gram492 box19941_29_gram493
private theorem box19941_29_gram491_checked : box19941_29_gram491.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram490_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram491_run box19941_29_gram491_left_eq box19941_29_gram491_right_eq box19941_29_gram492_checked box19941_29_gram493_checked

private def box19941_29_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram490_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram494_run0 : Option (Grid 12) := box19941_29_gram494_run0Rows.map Grid.ofRows
private theorem box19941_29_gram494_run0_eq : (box19941_29_gram490_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram494_run0 := by decide +kernel

private theorem box19941_29_gram494_run : box19941_29_gram490_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram494_run0 :=
  box19941_29_gram494_run0_eq

def box19941_29_gram494 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram494_checked : box19941_29_gram494.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram490_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram494_run (by decide +kernel)

def box19941_29_gram490 : Tree 12 := .split 14 0x61836571435181b3618354b1b34181b3b153b34143b1b251b153b341 1 11 (148429646392231) box19941_29_gram491 box19941_29_gram494
private theorem box19941_29_gram490_checked : box19941_29_gram490.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram484_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram490_run box19941_29_gram490_left_eq box19941_29_gram490_right_eq box19941_29_gram491_checked box19941_29_gram494_checked

def box19941_29_gram484 : Tree 12 := .split 0 0x0 4 11 (74327698933506) box19941_29_gram485 box19941_29_gram490
private theorem box19941_29_gram484_checked : box19941_29_gram484.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram483_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram484_run box19941_29_gram484_left_eq box19941_29_gram484_right_eq box19941_29_gram485_checked box19941_29_gram490_checked

private def box19941_29_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram483_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_29_gram495_run0 : Option (Grid 12) := box19941_29_gram495_run0Rows.map Grid.ofRows
private theorem box19941_29_gram495_run0_eq : (box19941_29_gram483_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_29_gram495_run0 := by decide +kernel

private theorem box19941_29_gram495_run : box19941_29_gram483_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_29_gram495_run0 :=
  box19941_29_gram495_run0_eq

private def box19941_29_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram495_run0 0 0 1 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram495_left : Option (Grid 12) := box19941_29_gram495_leftRows.map Grid.ofRows
private theorem box19941_29_gram495_left_eq : splitChild? row19941Orientation.signs box19941_29_gram495_run0 0 0 1 11 (164328847472839) false = box19941_29_gram495_left := by decide +kernel

private def box19941_29_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram495_run0 0 0 1 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram495_right : Option (Grid 12) := box19941_29_gram495_rightRows.map Grid.ofRows
private theorem box19941_29_gram495_right_eq : splitChild? row19941Orientation.signs box19941_29_gram495_run0 0 0 1 11 (164328847472839) true = box19941_29_gram495_right := by decide +kernel

private def box19941_29_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram495_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_29_gram496_run0 : Option (Grid 12) := box19941_29_gram496_run0Rows.map Grid.ofRows
private theorem box19941_29_gram496_run0_eq : (box19941_29_gram495_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram496_run0 := by decide +kernel

private theorem box19941_29_gram496_run : box19941_29_gram495_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram496_run0 :=
  box19941_29_gram496_run0_eq

private def box19941_29_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram496_run0 0 0 4 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram496_left : Option (Grid 12) := box19941_29_gram496_leftRows.map Grid.ofRows
private theorem box19941_29_gram496_left_eq : splitChild? row19941Orientation.signs box19941_29_gram496_run0 0 0 4 11 (74327698933506) false = box19941_29_gram496_left := by decide +kernel

private def box19941_29_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram496_run0 0 0 4 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram496_right : Option (Grid 12) := box19941_29_gram496_rightRows.map Grid.ofRows
private theorem box19941_29_gram496_right_eq : splitChild? row19941Orientation.signs box19941_29_gram496_run0 0 0 4 11 (74327698933506) true = box19941_29_gram496_right := by decide +kernel

private def box19941_29_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram496_left.bind (run row19941Orientation.signs 32 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_29_gram497_run0 : Option (Grid 12) := box19941_29_gram497_run0Rows.map Grid.ofRows
private theorem box19941_29_gram497_run0_eq : (box19941_29_gram496_left.bind (run row19941Orientation.signs 32 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1)) = box19941_29_gram497_run0 := by decide +kernel

private def box19941_29_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram497_run0.bind (run row19941Orientation.signs 21 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320))).map Grid.toRows)
private def box19941_29_gram497_run32 : Option (Grid 12) := box19941_29_gram497_run32Rows.map Grid.ofRows
private theorem box19941_29_gram497_run32_eq : (box19941_29_gram497_run0.bind (run row19941Orientation.signs 21 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320)) = box19941_29_gram497_run32 := by decide +kernel

private theorem box19941_29_gram497_run : box19941_29_gram496_left.bind (run row19941Orientation.signs 53 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1) = box19941_29_gram497_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1 box19941_29_gram497_run0_eq (box19941_29_gram497_run32_eq)

def box19941_29_gram497 : Tree 12 := .close 53 0x5362534154316320321054ba43ba65a763a7b4a5a5b3a653215360526532a35153415041543165206320321075ba54ba43bab4a5b3a5b754a5b3b7a3745321536052a53243517541a341534143b550b4b35454b3a2b3a243a341b041a5314231403143ba43b5a1b454b1
private theorem box19941_29_gram497_checked : box19941_29_gram497.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram496_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram497_run (by decide +kernel)

private def box19941_29_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram496_right.bind (run row19941Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box19941_29_gram498_run0 : Option (Grid 12) := box19941_29_gram498_run0Rows.map Grid.ofRows
private theorem box19941_29_gram498_run0_eq : (box19941_29_gram496_right.bind (run row19941Orientation.signs 1 0xa2b5)) = box19941_29_gram498_run0 := by decide +kernel

private theorem box19941_29_gram498_run : box19941_29_gram496_right.bind (run row19941Orientation.signs 1 0xa2b5) = box19941_29_gram498_run0 :=
  box19941_29_gram498_run0_eq

private def box19941_29_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram498_run0 0 0 3 11 (-53896785793549) false).map Grid.toRows)
private def box19941_29_gram498_left : Option (Grid 12) := box19941_29_gram498_leftRows.map Grid.ofRows
private theorem box19941_29_gram498_left_eq : splitChild? row19941Orientation.signs box19941_29_gram498_run0 0 0 3 11 (-53896785793549) false = box19941_29_gram498_left := by decide +kernel

private def box19941_29_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram498_run0 0 0 3 11 (-53896785793549) true).map Grid.toRows)
private def box19941_29_gram498_right : Option (Grid 12) := box19941_29_gram498_rightRows.map Grid.ofRows
private theorem box19941_29_gram498_right_eq : splitChild? row19941Orientation.signs box19941_29_gram498_run0 0 0 3 11 (-53896785793549) true = box19941_29_gram498_right := by decide +kernel

private def box19941_29_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram498_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_29_gram499_run0 : Option (Grid 12) := box19941_29_gram499_run0Rows.map Grid.ofRows
private theorem box19941_29_gram499_run0_eq : (box19941_29_gram498_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_29_gram499_run0 := by decide +kernel

private theorem box19941_29_gram499_run : box19941_29_gram498_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_29_gram499_run0 :=
  box19941_29_gram499_run0_eq

private def box19941_29_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram499_run0 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram499_left : Option (Grid 12) := box19941_29_gram499_leftRows.map Grid.ofRows
private theorem box19941_29_gram499_left_eq : splitChild? row19941Orientation.signs box19941_29_gram499_run0 0 0 4 11 (96827986068339) false = box19941_29_gram499_left := by decide +kernel

private def box19941_29_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram499_run0 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram499_right : Option (Grid 12) := box19941_29_gram499_rightRows.map Grid.ofRows
private theorem box19941_29_gram499_right_eq : splitChild? row19941Orientation.signs box19941_29_gram499_run0 0 0 4 11 (96827986068339) true = box19941_29_gram499_right := by decide +kernel

private def box19941_29_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram499_left.bind (run row19941Orientation.signs 14 0xa351a5b3a3414031a0b44351a0517541743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_29_gram500_run0 : Option (Grid 12) := box19941_29_gram500_run0Rows.map Grid.ofRows
private theorem box19941_29_gram500_run0_eq : (box19941_29_gram499_left.bind (run row19941Orientation.signs 14 0xa351a5b3a3414031a0b44351a0517541743043ba43b5a5b4a1b454b1)) = box19941_29_gram500_run0 := by decide +kernel

private theorem box19941_29_gram500_run : box19941_29_gram499_left.bind (run row19941Orientation.signs 14 0xa351a5b3a3414031a0b44351a0517541743043ba43b5a5b4a1b454b1) = box19941_29_gram500_run0 :=
  box19941_29_gram500_run0_eq

private def box19941_29_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram500_run0 0 0 1 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram500_left : Option (Grid 12) := box19941_29_gram500_leftRows.map Grid.ofRows
private theorem box19941_29_gram500_left_eq : splitChild? row19941Orientation.signs box19941_29_gram500_run0 0 0 1 11 (141828560338006) false = box19941_29_gram500_left := by decide +kernel

private def box19941_29_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram500_run0 0 0 1 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram500_right : Option (Grid 12) := box19941_29_gram500_rightRows.map Grid.ofRows
private theorem box19941_29_gram500_right_eq : splitChild? row19941Orientation.signs box19941_29_gram500_run0 0 0 1 11 (141828560338006) true = box19941_29_gram500_right := by decide +kernel

private def box19941_29_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram500_left.bind (run row19941Orientation.signs 23 0x74baa6536532b730632070b460526532632074ba60526571b04150414031b7306120605243515041b75454b1b051))).map Grid.toRows)
private def box19941_29_gram501_run0 : Option (Grid 12) := box19941_29_gram501_run0Rows.map Grid.ofRows
private theorem box19941_29_gram501_run0_eq : (box19941_29_gram500_left.bind (run row19941Orientation.signs 23 0x74baa6536532b730632070b460526532632074ba60526571b04150414031b7306120605243515041b75454b1b051)) = box19941_29_gram501_run0 := by decide +kernel

private theorem box19941_29_gram501_run : box19941_29_gram500_left.bind (run row19941Orientation.signs 23 0x74baa6536532b730632070b460526532632074ba60526571b04150414031b7306120605243515041b75454b1b051) = box19941_29_gram501_run0 :=
  box19941_29_gram501_run0_eq

private def box19941_29_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram501_run0 0 0 3 11 (-66181616358403) false).map Grid.toRows)
private def box19941_29_gram501_left : Option (Grid 12) := box19941_29_gram501_leftRows.map Grid.ofRows
private theorem box19941_29_gram501_left_eq : splitChild? row19941Orientation.signs box19941_29_gram501_run0 0 0 3 11 (-66181616358403) false = box19941_29_gram501_left := by decide +kernel

private def box19941_29_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram501_run0 0 0 3 11 (-66181616358403) true).map Grid.toRows)
private def box19941_29_gram501_right : Option (Grid 12) := box19941_29_gram501_rightRows.map Grid.ofRows
private theorem box19941_29_gram501_right_eq : splitChild? row19941Orientation.signs box19941_29_gram501_run0 0 0 3 11 (-66181616358403) true = box19941_29_gram501_right := by decide +kernel

private def box19941_29_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram501_left.bind (run row19941Orientation.signs 11 0xa35174bab6a7a5b3b7a3a3515341543143baa5b3b730))).map Grid.toRows)
private def box19941_29_gram502_run0 : Option (Grid 12) := box19941_29_gram502_run0Rows.map Grid.ofRows
private theorem box19941_29_gram502_run0_eq : (box19941_29_gram501_left.bind (run row19941Orientation.signs 11 0xa35174bab6a7a5b3b7a3a3515341543143baa5b3b730)) = box19941_29_gram502_run0 := by decide +kernel

private theorem box19941_29_gram502_run : box19941_29_gram501_left.bind (run row19941Orientation.signs 11 0xa35174bab6a7a5b3b7a3a3515341543143baa5b3b730) = box19941_29_gram502_run0 :=
  box19941_29_gram502_run0_eq

private def box19941_29_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram502_run0 0 0 1 11 (130578416770589) false).map Grid.toRows)
private def box19941_29_gram502_left : Option (Grid 12) := box19941_29_gram502_leftRows.map Grid.ofRows
private theorem box19941_29_gram502_left_eq : splitChild? row19941Orientation.signs box19941_29_gram502_run0 0 0 1 11 (130578416770589) false = box19941_29_gram502_left := by decide +kernel

private def box19941_29_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram502_run0 0 0 1 11 (130578416770589) true).map Grid.toRows)
private def box19941_29_gram502_right : Option (Grid 12) := box19941_29_gram502_rightRows.map Grid.ofRows
private theorem box19941_29_gram502_right_eq : splitChild? row19941Orientation.signs box19941_29_gram502_run0 0 0 1 11 (130578416770589) true = box19941_29_gram502_right := by decide +kernel

private def box19941_29_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram502_left.bind (run row19941Orientation.signs 25 0xa36263b0b63063b8b6a760b3a65360526532b671a35153415041b73063206120321021b5b253a2536052a5b154b150b1b051))).map Grid.toRows)
private def box19941_29_gram503_run0 : Option (Grid 12) := box19941_29_gram503_run0Rows.map Grid.ofRows
private theorem box19941_29_gram503_run0_eq : (box19941_29_gram502_left.bind (run row19941Orientation.signs 25 0xa36263b0b63063b8b6a760b3a65360526532b671a35153415041b73063206120321021b5b253a2536052a5b154b150b1b051)) = box19941_29_gram503_run0 := by decide +kernel

private theorem box19941_29_gram503_run : box19941_29_gram502_left.bind (run row19941Orientation.signs 25 0xa36263b0b63063b8b6a760b3a65360526532b671a35153415041b73063206120321021b5b253a2536052a5b154b150b1b051) = box19941_29_gram503_run0 :=
  box19941_29_gram503_run0_eq

def box19941_29_gram503 : Tree 12 := .close 25 0xa36263b0b63063b8b6a760b3a65360526532b671a35153415041b73063206120321021b5b253a2536052a5b154b150b1b051
private theorem box19941_29_gram503_checked : box19941_29_gram503.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram502_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram503_run (by decide +kernel)

private def box19941_29_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram502_right.bind (run row19941Orientation.signs 22 0x53625341543132b06320321043ba65a721b575b4a5b3b7a3a653b253605254b153b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_29_gram504_run0 : Option (Grid 12) := box19941_29_gram504_run0Rows.map Grid.ofRows
private theorem box19941_29_gram504_run0_eq : (box19941_29_gram502_right.bind (run row19941Orientation.signs 22 0x53625341543132b06320321043ba65a721b575b4a5b3b7a3a653b253605254b153b150b1b051b341b041b731)) = box19941_29_gram504_run0 := by decide +kernel

private theorem box19941_29_gram504_run : box19941_29_gram502_right.bind (run row19941Orientation.signs 22 0x53625341543132b06320321043ba65a721b575b4a5b3b7a3a653b253605254b153b150b1b051b341b041b731) = box19941_29_gram504_run0 :=
  box19941_29_gram504_run0_eq

def box19941_29_gram504 : Tree 12 := .close 22 0x53625341543132b06320321043ba65a721b575b4a5b3b7a3a653b253605254b153b150b1b051b341b041b731
private theorem box19941_29_gram504_checked : box19941_29_gram504.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram502_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram504_run (by decide +kernel)

def box19941_29_gram502 : Tree 12 := .split 11 0xa35174bab6a7a5b3b7a3a3515341543143baa5b3b730 1 11 (130578416770589) box19941_29_gram503 box19941_29_gram504
private theorem box19941_29_gram502_checked : box19941_29_gram502.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram501_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram502_run box19941_29_gram502_left_eq box19941_29_gram502_right_eq box19941_29_gram503_checked box19941_29_gram504_checked

private def box19941_29_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram501_right.bind (run row19941Orientation.signs 13 0x5362534154316320321043ba65a721b575b4a5b3b7a3b253b730))).map Grid.toRows)
private def box19941_29_gram505_run0 : Option (Grid 12) := box19941_29_gram505_run0Rows.map Grid.ofRows
private theorem box19941_29_gram505_run0_eq : (box19941_29_gram501_right.bind (run row19941Orientation.signs 13 0x5362534154316320321043ba65a721b575b4a5b3b7a3b253b730)) = box19941_29_gram505_run0 := by decide +kernel

private theorem box19941_29_gram505_run : box19941_29_gram501_right.bind (run row19941Orientation.signs 13 0x5362534154316320321043ba65a721b575b4a5b3b7a3b253b730) = box19941_29_gram505_run0 :=
  box19941_29_gram505_run0_eq

def box19941_29_gram505 : Tree 12 := .close 13 0x5362534154316320321043ba65a721b575b4a5b3b7a3b253b730
private theorem box19941_29_gram505_checked : box19941_29_gram505.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram501_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram505_run (by decide +kernel)

def box19941_29_gram501 : Tree 12 := .split 23 0x74baa6536532b730632070b460526532632074ba60526571b04150414031b7306120605243515041b75454b1b051 3 11 (-66181616358403) box19941_29_gram502 box19941_29_gram505
private theorem box19941_29_gram501_checked : box19941_29_gram501.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram500_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram501_run box19941_29_gram501_left_eq box19941_29_gram501_right_eq box19941_29_gram502_checked box19941_29_gram505_checked

private def box19941_29_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram500_right.bind (run row19941Orientation.signs 32 0xa263a653a253a362a63265326381a351534132b06180a63043ba63b886a7a1b4a0b4a354a8b387b3a5b3a2b381b361b3a0b3b683b253605254b143b150b1b671b051b341b041b731))).map Grid.toRows)
private def box19941_29_gram506_run0 : Option (Grid 12) := box19941_29_gram506_run0Rows.map Grid.ofRows
private theorem box19941_29_gram506_run0_eq : (box19941_29_gram500_right.bind (run row19941Orientation.signs 32 0xa263a653a253a362a63265326381a351534132b06180a63043ba63b886a7a1b4a0b4a354a8b387b3a5b3a2b381b361b3a0b3b683b253605254b143b150b1b671b051b341b041b731)) = box19941_29_gram506_run0 := by decide +kernel

private def box19941_29_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram506_run0.bind (run row19941Orientation.signs 4 0xa263a653a253a362))).map Grid.toRows)
private def box19941_29_gram506_run32 : Option (Grid 12) := box19941_29_gram506_run32Rows.map Grid.ofRows
private theorem box19941_29_gram506_run32_eq : (box19941_29_gram506_run0.bind (run row19941Orientation.signs 4 0xa263a653a253a362)) = box19941_29_gram506_run32 := by decide +kernel

private theorem box19941_29_gram506_run : box19941_29_gram500_right.bind (run row19941Orientation.signs 36 0xa263a653a253a362a63265326381a351534132b06180a63043ba63b886a7a1b4a0b4a354a8b387b3a5b3a2b381b361b3a0b3b683b253605254b143b150b1b671b051b341b041b731) = box19941_29_gram506_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa263a653a253a362a63265326381a351534132b06180a63043ba63b886a7a1b4a0b4a354a8b387b3a5b3a2b381b361b3a0b3b683b253605254b143b150b1b671b051b341b041b731 box19941_29_gram506_run0_eq (box19941_29_gram506_run32_eq)

def box19941_29_gram506 : Tree 12 := .close 36 0xa263a653a253a362a63265326381a351534132b06180a63043ba63b886a7a1b4a0b4a354a8b387b3a5b3a2b381b361b3a0b3b683b253605254b143b150b1b671b051b341b041b731
private theorem box19941_29_gram506_checked : box19941_29_gram506.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram500_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram506_run (by decide +kernel)

def box19941_29_gram500 : Tree 12 := .split 14 0xa351a5b3a3414031a0b44351a0517541743043ba43b5a5b4a1b454b1 1 11 (141828560338006) box19941_29_gram501 box19941_29_gram506
private theorem box19941_29_gram500_checked : box19941_29_gram500.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram499_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram500_run box19941_29_gram500_left_eq box19941_29_gram500_right_eq box19941_29_gram501_checked box19941_29_gram506_checked

private def box19941_29_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram499_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1))).map Grid.toRows)
private def box19941_29_gram507_run0 : Option (Grid 12) := box19941_29_gram507_run0Rows.map Grid.ofRows
private theorem box19941_29_gram507_run0_eq : (box19941_29_gram499_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1)) = box19941_29_gram507_run0 := by decide +kernel

private theorem box19941_29_gram507_run : box19941_29_gram499_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1) = box19941_29_gram507_run0 :=
  box19941_29_gram507_run0_eq

private def box19941_29_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram507_run0 0 0 1 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram507_left : Option (Grid 12) := box19941_29_gram507_leftRows.map Grid.ofRows
private theorem box19941_29_gram507_left_eq : splitChild? row19941Orientation.signs box19941_29_gram507_run0 0 0 1 11 (141828560338006) false = box19941_29_gram507_left := by decide +kernel

private def box19941_29_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram507_run0 0 0 1 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram507_right : Option (Grid 12) := box19941_29_gram507_rightRows.map Grid.ofRows
private theorem box19941_29_gram507_right_eq : splitChild? row19941Orientation.signs box19941_29_gram507_run0 0 0 1 11 (141828560338006) true = box19941_29_gram507_right := by decide +kernel

private def box19941_29_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram507_left.bind (run row19941Orientation.signs 11 0x74bab73070b4403174baa3517541b730a1b4b051b731))).map Grid.toRows)
private def box19941_29_gram508_run0 : Option (Grid 12) := box19941_29_gram508_run0Rows.map Grid.ofRows
private theorem box19941_29_gram508_run0_eq : (box19941_29_gram507_left.bind (run row19941Orientation.signs 11 0x74bab73070b4403174baa3517541b730a1b4b051b731)) = box19941_29_gram508_run0 := by decide +kernel

private theorem box19941_29_gram508_run : box19941_29_gram507_left.bind (run row19941Orientation.signs 11 0x74bab73070b4403174baa3517541b730a1b4b051b731) = box19941_29_gram508_run0 :=
  box19941_29_gram508_run0_eq

private def box19941_29_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram508_run0 0 0 3 11 (-66181616358403) false).map Grid.toRows)
private def box19941_29_gram508_left : Option (Grid 12) := box19941_29_gram508_leftRows.map Grid.ofRows
private theorem box19941_29_gram508_left_eq : splitChild? row19941Orientation.signs box19941_29_gram508_run0 0 0 3 11 (-66181616358403) false = box19941_29_gram508_left := by decide +kernel

private def box19941_29_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram508_run0 0 0 3 11 (-66181616358403) true).map Grid.toRows)
private def box19941_29_gram508_right : Option (Grid 12) := box19941_29_gram508_rightRows.map Grid.ofRows
private theorem box19941_29_gram508_right_eq : splitChild? row19941Orientation.signs box19941_29_gram508_run0 0 0 3 11 (-66181616358403) true = box19941_29_gram508_right := by decide +kernel

private def box19941_29_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram508_left.bind (run row19941Orientation.signs 13 0x9081937190419174618342b1978174ba91a4a97487b381b3b730))).map Grid.toRows)
private def box19941_29_gram509_run0 : Option (Grid 12) := box19941_29_gram509_run0Rows.map Grid.ofRows
private theorem box19941_29_gram509_run0_eq : (box19941_29_gram508_left.bind (run row19941Orientation.signs 13 0x9081937190419174618342b1978174ba91a4a97487b381b3b730)) = box19941_29_gram509_run0 := by decide +kernel

private theorem box19941_29_gram509_run : box19941_29_gram508_left.bind (run row19941Orientation.signs 13 0x9081937190419174618342b1978174ba91a4a97487b381b3b730) = box19941_29_gram509_run0 :=
  box19941_29_gram509_run0_eq

private def box19941_29_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram509_run0 0 0 4 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram509_left : Option (Grid 12) := box19941_29_gram509_leftRows.map Grid.ofRows
private theorem box19941_29_gram509_left_eq : splitChild? row19941Orientation.signs box19941_29_gram509_run0 0 0 4 11 (108078129635756) false = box19941_29_gram509_left := by decide +kernel

private def box19941_29_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram509_run0 0 0 4 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram509_right : Option (Grid 12) := box19941_29_gram509_rightRows.map Grid.ofRows
private theorem box19941_29_gram509_right_eq : splitChild? row19941Orientation.signs box19941_29_gram509_run0 0 0 4 11 (108078129635756) true = box19941_29_gram509_right := by decide +kernel

private def box19941_29_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram509_left.bind (run row19941Orientation.signs 32 0x74ba93b8b6a7a296b974b754a2b3a6536532a35163203210a5b32153605265716120321060526032a34150414031213092b3b253435143ba93b8a9b475b4a1b4b97454b1))).map Grid.toRows)
private def box19941_29_gram510_run0 : Option (Grid 12) := box19941_29_gram510_run0Rows.map Grid.ofRows
private theorem box19941_29_gram510_run0_eq : (box19941_29_gram509_left.bind (run row19941Orientation.signs 32 0x74ba93b8b6a7a296b974b754a2b3a6536532a35163203210a5b32153605265716120321060526032a34150414031213092b3b253435143ba93b8a9b475b4a1b4b97454b1)) = box19941_29_gram510_run0 := by decide +kernel

private def box19941_29_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram510_run0.bind (run row19941Orientation.signs 2 0x74ba93b8))).map Grid.toRows)
private def box19941_29_gram510_run32 : Option (Grid 12) := box19941_29_gram510_run32Rows.map Grid.ofRows
private theorem box19941_29_gram510_run32_eq : (box19941_29_gram510_run0.bind (run row19941Orientation.signs 2 0x74ba93b8)) = box19941_29_gram510_run32 := by decide +kernel

private theorem box19941_29_gram510_run : box19941_29_gram509_left.bind (run row19941Orientation.signs 34 0x74ba93b8b6a7a296b974b754a2b3a6536532a35163203210a5b32153605265716120321060526032a34150414031213092b3b253435143ba93b8a9b475b4a1b4b97454b1) = box19941_29_gram510_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x74ba93b8b6a7a296b974b754a2b3a6536532a35163203210a5b32153605265716120321060526032a34150414031213092b3b253435143ba93b8a9b475b4a1b4b97454b1 box19941_29_gram510_run0_eq (box19941_29_gram510_run32_eq)

private def box19941_29_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram510_run32 0 0 1 11 (130578416770589) false).map Grid.toRows)
private def box19941_29_gram510_left : Option (Grid 12) := box19941_29_gram510_leftRows.map Grid.ofRows
private theorem box19941_29_gram510_left_eq : splitChild? row19941Orientation.signs box19941_29_gram510_run32 0 0 1 11 (130578416770589) false = box19941_29_gram510_left := by decide +kernel

private def box19941_29_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram510_run32 0 0 1 11 (130578416770589) true).map Grid.toRows)
private def box19941_29_gram510_right : Option (Grid 12) := box19941_29_gram510_rightRows.map Grid.ofRows
private theorem box19941_29_gram510_right_eq : splitChild? row19941Orientation.signs box19941_29_gram510_run32 0 0 1 11 (130578416770589) true = box19941_29_gram510_right := by decide +kernel

private def box19941_29_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram510_left.bind (run row19941Orientation.signs 29 0x312032ba21baa276729472b39783b25372535362a63242b1a351534121306320321074ba93b8429621b5a5b4b97487b364b154b1b671b7416120))).map Grid.toRows)
private def box19941_29_gram511_run0 : Option (Grid 12) := box19941_29_gram511_run0Rows.map Grid.ofRows
private theorem box19941_29_gram511_run0_eq : (box19941_29_gram510_left.bind (run row19941Orientation.signs 29 0x312032ba21baa276729472b39783b25372535362a63242b1a351534121306320321074ba93b8429621b5a5b4b97487b364b154b1b671b7416120)) = box19941_29_gram511_run0 := by decide +kernel

private theorem box19941_29_gram511_run : box19941_29_gram510_left.bind (run row19941Orientation.signs 29 0x312032ba21baa276729472b39783b25372535362a63242b1a351534121306320321074ba93b8429621b5a5b4b97487b364b154b1b671b7416120) = box19941_29_gram511_run0 :=
  box19941_29_gram511_run0_eq

def box19941_29_gram511 : Tree 12 := .close 29 0x312032ba21baa276729472b39783b25372535362a63242b1a351534121306320321074ba93b8429621b5a5b4b97487b364b154b1b671b7416120
private theorem box19941_29_gram511_checked : box19941_29_gram511.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram510_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram511_run (by decide +kernel)

private def box19941_29_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram510_right.bind (run row19941Orientation.signs 28 0xa362a34163b032b0b630b62063203210a1b4609490749783a653b253215390626052a5b164b153b143b150b1b671b051b341b731b0316120))).map Grid.toRows)
private def box19941_29_gram512_run0 : Option (Grid 12) := box19941_29_gram512_run0Rows.map Grid.ofRows
private theorem box19941_29_gram512_run0_eq : (box19941_29_gram510_right.bind (run row19941Orientation.signs 28 0xa362a34163b032b0b630b62063203210a1b4609490749783a653b253215390626052a5b164b153b143b150b1b671b051b341b731b0316120)) = box19941_29_gram512_run0 := by decide +kernel

private theorem box19941_29_gram512_run : box19941_29_gram510_right.bind (run row19941Orientation.signs 28 0xa362a34163b032b0b630b62063203210a1b4609490749783a653b253215390626052a5b164b153b143b150b1b671b051b341b731b0316120) = box19941_29_gram512_run0 :=
  box19941_29_gram512_run0_eq

def box19941_29_gram512 : Tree 12 := .close 28 0xa362a34163b032b0b630b62063203210a1b4609490749783a653b253215390626052a5b164b153b143b150b1b671b051b341b731b0316120
private theorem box19941_29_gram512_checked : box19941_29_gram512.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram510_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram512_run (by decide +kernel)

def box19941_29_gram510 : Tree 12 := .split 34 0x74ba93b8b6a7a296b974b754a2b3a6536532a35163203210a5b32153605265716120321060526032a34150414031213092b3b253435143ba93b8a9b475b4a1b4b97454b1 1 11 (130578416770589) box19941_29_gram511 box19941_29_gram512
private theorem box19941_29_gram510_checked : box19941_29_gram510.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram509_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram510_run box19941_29_gram510_left_eq box19941_29_gram510_right_eq box19941_29_gram511_checked box19941_29_gram512_checked

private def box19941_29_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram509_right.bind (run row19941Orientation.signs 32 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983b632653264b1b691a3916391937174ba93b8b974a97491749783b683615265326391b671b74174ba93b8b974917487b39783b74174ba93b887b354b1b741b940))).map Grid.toRows)
private def box19941_29_gram513_run0 : Option (Grid 12) := box19941_29_gram513_run0Rows.map Grid.ofRows
private theorem box19941_29_gram513_run0_eq : (box19941_29_gram509_right.bind (run row19941Orientation.signs 32 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983b632653264b1b691a3916391937174ba93b8b974a97491749783b683615265326391b671b74174ba93b8b974917487b39783b74174ba93b887b354b1b741b940)) = box19941_29_gram513_run0 := by decide +kernel

private def box19941_29_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram513_run0.bind (run row19941Orientation.signs 12 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983))).map Grid.toRows)
private def box19941_29_gram513_run32 : Option (Grid 12) := box19941_29_gram513_run32Rows.map Grid.ofRows
private theorem box19941_29_gram513_run32_eq : (box19941_29_gram513_run0.bind (run row19941Orientation.signs 12 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983)) = box19941_29_gram513_run32 := by decide +kernel

private theorem box19941_29_gram513_run : box19941_29_gram509_right.bind (run row19941Orientation.signs 44 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983b632653264b1b691a3916391937174ba93b8b974a97491749783b683615265326391b671b74174ba93b8b974917487b39783b74174ba93b887b354b1b741b940) = box19941_29_gram513_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983b632653264b1b691a3916391937174ba93b8b974a97491749783b683615265326391b671b74174ba93b8b974917487b39783b74174ba93b887b354b1b741b940 box19941_29_gram513_run0_eq (box19941_29_gram513_run32_eq)

def box19941_29_gram513 : Tree 12 := .close 44 0x42baa2964296a675a9b475b4a974a6b3a5b3a2b392b3b983b632653264b1b691a3916391937174ba93b8b974a97491749783b683615265326391b671b74174ba93b8b974917487b39783b74174ba93b887b354b1b741b940
private theorem box19941_29_gram513_checked : box19941_29_gram513.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram509_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram513_run (by decide +kernel)

def box19941_29_gram509 : Tree 12 := .split 13 0x9081937190419174618342b1978174ba91a4a97487b381b3b730 4 11 (108078129635756) box19941_29_gram510 box19941_29_gram513
private theorem box19941_29_gram509_checked : box19941_29_gram509.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram508_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram509_run box19941_29_gram509_left_eq box19941_29_gram509_right_eq box19941_29_gram510_checked box19941_29_gram513_checked

private def box19941_29_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram508_right.bind (run row19941Orientation.signs 32 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a35175312130b6206320321074ba93b821b5b97487b3a5b3b253536260526532603250b1b6716571a351b73021306120321074ba63b821b5a5b3b083b253b671b730))).map Grid.toRows)
private def box19941_29_gram514_run0 : Option (Grid 12) := box19941_29_gram514_run0Rows.map Grid.ofRows
private theorem box19941_29_gram514_run0_eq : (box19941_29_gram508_right.bind (run row19941Orientation.signs 32 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a35175312130b6206320321074ba93b821b5b97487b3a5b3b253536260526532603250b1b6716571a351b73021306120321074ba63b821b5a5b3b083b253b671b730)) = box19941_29_gram514_run0 := by decide +kernel

private def box19941_29_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram514_run0.bind (run row19941Orientation.signs 16 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a351))).map Grid.toRows)
private def box19941_29_gram514_run32 : Option (Grid 12) := box19941_29_gram514_run32Rows.map Grid.ofRows
private theorem box19941_29_gram514_run32_eq : (box19941_29_gram514_run0.bind (run row19941Orientation.signs 16 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a351)) = box19941_29_gram514_run32 := by decide +kernel

private theorem box19941_29_gram514_run : box19941_29_gram508_right.bind (run row19941Orientation.signs 48 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a35175312130b6206320321074ba93b821b5b97487b3a5b3b253536260526532603250b1b6716571a351b73021306120321074ba63b821b5a5b3b083b253b671b730) = box19941_29_gram514_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a35175312130b6206320321074ba93b821b5b97487b3a5b3b253536260526532603250b1b6716571a351b73021306120321074ba63b821b5a5b3b083b253b671b730 box19941_29_gram514_run0_eq (box19941_29_gram514_run32_eq)

def box19941_29_gram514 : Tree 12 := .close 48 0x321032ba21baa2767294a6b3a2b392b39783b683b25372535362b63242b1a35175312130b6206320321074ba93b821b5b97487b3a5b3b253536260526532603250b1b6716571a351b73021306120321074ba63b821b5a5b3b083b253b671b730
private theorem box19941_29_gram514_checked : box19941_29_gram514.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram508_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram514_run (by decide +kernel)

def box19941_29_gram508 : Tree 12 := .split 11 0x74bab73070b4403174baa3517541b730a1b4b051b731 3 11 (-66181616358403) box19941_29_gram509 box19941_29_gram514
private theorem box19941_29_gram508_checked : box19941_29_gram508.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram507_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram508_run box19941_29_gram508_left_eq box19941_29_gram508_right_eq box19941_29_gram509_checked box19941_29_gram514_checked

private def box19941_29_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram507_right.bind (run row19941Orientation.signs 25 0x32a6a27663b5a6b3a2b3b683b253b63265326381b341a34132b043baa1b481b361b3b683b25343b1b671b051b341b731b031))).map Grid.toRows)
private def box19941_29_gram515_run0 : Option (Grid 12) := box19941_29_gram515_run0Rows.map Grid.ofRows
private theorem box19941_29_gram515_run0_eq : (box19941_29_gram507_right.bind (run row19941Orientation.signs 25 0x32a6a27663b5a6b3a2b3b683b253b63265326381b341a34132b043baa1b481b361b3b683b25343b1b671b051b341b731b031)) = box19941_29_gram515_run0 := by decide +kernel

private theorem box19941_29_gram515_run : box19941_29_gram507_right.bind (run row19941Orientation.signs 25 0x32a6a27663b5a6b3a2b3b683b253b63265326381b341a34132b043baa1b481b361b3b683b25343b1b671b051b341b731b031) = box19941_29_gram515_run0 :=
  box19941_29_gram515_run0_eq

def box19941_29_gram515 : Tree 12 := .close 25 0x32a6a27663b5a6b3a2b3b683b253b63265326381b341a34132b043baa1b481b361b3b683b25343b1b671b051b341b731b031
private theorem box19941_29_gram515_checked : box19941_29_gram515.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram507_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram515_run (by decide +kernel)

def box19941_29_gram507 : Tree 12 := .split 4 0x435143baa5b454b1 1 11 (141828560338006) box19941_29_gram508 box19941_29_gram515
private theorem box19941_29_gram507_checked : box19941_29_gram507.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram499_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram507_run box19941_29_gram507_left_eq box19941_29_gram507_right_eq box19941_29_gram508_checked box19941_29_gram515_checked

def box19941_29_gram499 : Tree 12 := .split 2 0x708181b3 4 11 (96827986068339) box19941_29_gram500 box19941_29_gram507
private theorem box19941_29_gram499_checked : box19941_29_gram499.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram498_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram499_run box19941_29_gram499_left_eq box19941_29_gram499_right_eq box19941_29_gram500_checked box19941_29_gram507_checked

private def box19941_29_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram498_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253))).map Grid.toRows)
private def box19941_29_gram516_run0 : Option (Grid 12) := box19941_29_gram516_run0Rows.map Grid.ofRows
private theorem box19941_29_gram516_run0_eq : (box19941_29_gram498_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253)) = box19941_29_gram516_run0 := by decide +kernel

private theorem box19941_29_gram516_run : box19941_29_gram498_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253) = box19941_29_gram516_run0 :=
  box19941_29_gram516_run0_eq

def box19941_29_gram516 : Tree 12 := .close 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253
private theorem box19941_29_gram516_checked : box19941_29_gram516.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram498_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram516_run (by decide +kernel)

def box19941_29_gram498 : Tree 12 := .split 1 0xa2b5 3 11 (-53896785793549) box19941_29_gram499 box19941_29_gram516
private theorem box19941_29_gram498_checked : box19941_29_gram498.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram496_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram498_run box19941_29_gram498_left_eq box19941_29_gram498_right_eq box19941_29_gram499_checked box19941_29_gram516_checked

def box19941_29_gram496 : Tree 12 := .split 1 0xb051 4 11 (74327698933506) box19941_29_gram497 box19941_29_gram498
private theorem box19941_29_gram496_checked : box19941_29_gram496.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram495_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram496_run box19941_29_gram496_left_eq box19941_29_gram496_right_eq box19941_29_gram497_checked box19941_29_gram498_checked

private def box19941_29_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram495_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_29_gram517_run0 : Option (Grid 12) := box19941_29_gram517_run0Rows.map Grid.ofRows
private theorem box19941_29_gram517_run0_eq : (box19941_29_gram495_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_29_gram517_run0 := by decide +kernel

private theorem box19941_29_gram517_run : box19941_29_gram495_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_29_gram517_run0 :=
  box19941_29_gram517_run0_eq

def box19941_29_gram517 : Tree 12 := .close 1 0xb081
private theorem box19941_29_gram517_checked : box19941_29_gram517.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram495_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram517_run (by decide +kernel)

def box19941_29_gram495 : Tree 12 := .split 2 0xb083b253 1 11 (164328847472839) box19941_29_gram496 box19941_29_gram517
private theorem box19941_29_gram495_checked : box19941_29_gram495.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram483_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram495_run box19941_29_gram495_left_eq box19941_29_gram495_right_eq box19941_29_gram496_checked box19941_29_gram517_checked

def box19941_29_gram483 : Tree 12 := .split 0 0x0 3 11 (-78466446923257) box19941_29_gram484 box19941_29_gram495
theorem box19941_29_gram483_checked : box19941_29_gram483.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram482_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram483_run box19941_29_gram483_left_eq box19941_29_gram483_right_eq box19941_29_gram484_checked box19941_29_gram495_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
