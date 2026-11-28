module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_28_gram457_run : box19941_28_gram456_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram456_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram456_left

private def box19941_28_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_left 0 0 3 11 (-78898138320516) false).map Grid.toRows)
private def box19941_28_gram457_left : Option (Grid 12) := box19941_28_gram457_leftRows.map Grid.ofRows
private theorem box19941_28_gram457_left_eq : splitChild? row19941Orientation.signs box19941_28_gram456_left 0 0 3 11 (-78898138320516) false = box19941_28_gram457_left := by decide +kernel

private def box19941_28_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_left 0 0 3 11 (-78898138320516) true).map Grid.toRows)
private def box19941_28_gram457_right : Option (Grid 12) := box19941_28_gram457_rightRows.map Grid.ofRows
private theorem box19941_28_gram457_right_eq : splitChild? row19941Orientation.signs box19941_28_gram456_left 0 0 3 11 (-78898138320516) true = box19941_28_gram457_right := by decide +kernel

private theorem box19941_28_gram458_run : box19941_28_gram457_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram457_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram457_left

private def box19941_28_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram457_left 0 0 4 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram458_left : Option (Grid 12) := box19941_28_gram458_leftRows.map Grid.ofRows
private theorem box19941_28_gram458_left_eq : splitChild? row19941Orientation.signs box19941_28_gram457_left 0 0 4 11 (73869947641292) false = box19941_28_gram458_left := by decide +kernel

private def box19941_28_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram457_left 0 0 4 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram458_right : Option (Grid 12) := box19941_28_gram458_rightRows.map Grid.ofRows
private theorem box19941_28_gram458_right_eq : splitChild? row19941Orientation.signs box19941_28_gram457_left 0 0 4 11 (73869947641292) true = box19941_28_gram458_right := by decide +kernel

private def box19941_28_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram458_left.bind (run row19941Orientation.signs 2 0x423143b1))).map Grid.toRows)
private def box19941_28_gram459_run0 : Option (Grid 12) := box19941_28_gram459_run0Rows.map Grid.ofRows
private theorem box19941_28_gram459_run0_eq : (box19941_28_gram458_left.bind (run row19941Orientation.signs 2 0x423143b1)) = box19941_28_gram459_run0 := by decide +kernel

private theorem box19941_28_gram459_run : box19941_28_gram458_left.bind (run row19941Orientation.signs 2 0x423143b1) = box19941_28_gram459_run0 :=
  box19941_28_gram459_run0_eq

private def box19941_28_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram459_run0 0 0 1 11 (149750625858708) false).map Grid.toRows)
private def box19941_28_gram459_left : Option (Grid 12) := box19941_28_gram459_leftRows.map Grid.ofRows
private theorem box19941_28_gram459_left_eq : splitChild? row19941Orientation.signs box19941_28_gram459_run0 0 0 1 11 (149750625858708) false = box19941_28_gram459_left := by decide +kernel

private def box19941_28_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram459_run0 0 0 1 11 (149750625858708) true).map Grid.toRows)
private def box19941_28_gram459_right : Option (Grid 12) := box19941_28_gram459_rightRows.map Grid.ofRows
private theorem box19941_28_gram459_right_eq : splitChild? row19941Orientation.signs box19941_28_gram459_run0 0 0 1 11 (149750625858708) true = box19941_28_gram459_right := by decide +kernel

private def box19941_28_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram459_left.bind (run row19941Orientation.signs 4 0xa24343b1b051b731))).map Grid.toRows)
private def box19941_28_gram460_run0 : Option (Grid 12) := box19941_28_gram460_run0Rows.map Grid.ofRows
private theorem box19941_28_gram460_run0_eq : (box19941_28_gram459_left.bind (run row19941Orientation.signs 4 0xa24343b1b051b731)) = box19941_28_gram460_run0 := by decide +kernel

private theorem box19941_28_gram460_run : box19941_28_gram459_left.bind (run row19941Orientation.signs 4 0xa24343b1b051b731) = box19941_28_gram460_run0 :=
  box19941_28_gram460_run0_eq

private def box19941_28_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram460_run0 0 0 4 11 (51324154950001) false).map Grid.toRows)
private def box19941_28_gram460_left : Option (Grid 12) := box19941_28_gram460_leftRows.map Grid.ofRows
private theorem box19941_28_gram460_left_eq : splitChild? row19941Orientation.signs box19941_28_gram460_run0 0 0 4 11 (51324154950001) false = box19941_28_gram460_left := by decide +kernel

private def box19941_28_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram460_run0 0 0 4 11 (51324154950001) true).map Grid.toRows)
private def box19941_28_gram460_right : Option (Grid 12) := box19941_28_gram460_rightRows.map Grid.ofRows
private theorem box19941_28_gram460_right_eq : splitChild? row19941Orientation.signs box19941_28_gram460_run0 0 0 4 11 (51324154950001) true = box19941_28_gram460_right := by decide +kernel

private def box19941_28_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram460_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341))).map Grid.toRows)
private def box19941_28_gram461_run0 : Option (Grid 12) := box19941_28_gram461_run0Rows.map Grid.ofRows
private theorem box19941_28_gram461_run0_eq : (box19941_28_gram460_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341)) = box19941_28_gram461_run0 := by decide +kernel

private theorem box19941_28_gram461_run : box19941_28_gram460_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341) = box19941_28_gram461_run0 :=
  box19941_28_gram461_run0_eq

def box19941_28_gram461 : Tree 12 := .close 3 0xb3a443b1b341
private theorem box19941_28_gram461_checked : box19941_28_gram461.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram460_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram461_run (by decide +kernel)

private def box19941_28_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram460_right.bind (run row19941Orientation.signs 32 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a786a750b4a8b387b3a5b381b387a36183a653605265326381b341b0414031612043ba50b4a8b3a5b381b36052b341a341b0415041a531403143baa1b454b1b341))).map Grid.toRows)
private def box19941_28_gram462_run0 : Option (Grid 12) := box19941_28_gram462_run0Rows.map Grid.ofRows
private theorem box19941_28_gram462_run0_eq : (box19941_28_gram460_right.bind (run row19941Orientation.signs 32 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a786a750b4a8b387b3a5b381b387a36183a653605265326381b341b0414031612043ba50b4a8b3a5b381b36052b341a341b0415041a531403143baa1b454b1b341)) = box19941_28_gram462_run0 := by decide +kernel

private def box19941_28_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram462_run0.bind (run row19941Orientation.signs 21 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a7))).map Grid.toRows)
private def box19941_28_gram462_run32 : Option (Grid 12) := box19941_28_gram462_run32Rows.map Grid.ofRows
private theorem box19941_28_gram462_run32_eq : (box19941_28_gram462_run0.bind (run row19941Orientation.signs 21 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a7)) = box19941_28_gram462_run32 := by decide +kernel

private theorem box19941_28_gram462_run : box19941_28_gram460_right.bind (run row19941Orientation.signs 53 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a786a750b4a8b387b3a5b381b387a36183a653605265326381b341b0414031612043ba50b4a8b3a5b381b36052b341a341b0415041a531403143baa1b454b1b341) = box19941_28_gram462_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a786a750b4a8b387b3a5b381b387a36183a653605265326381b341b0414031612043ba50b4a8b3a5b381b36052b341a341b0415041a531403143baa1b454b1b341 box19941_28_gram462_run0_eq (box19941_28_gram462_run32_eq)

def box19941_28_gram462 : Tree 12 := .close 53 0xa36263b0b630b6a7a67560b4a5b3a653a253605265326381b671b341b041403164b0618075ba43bab6a786a750b4a8b387b3a5b381b387a36183a653605265326381b341b0414031612043ba50b4a8b3a5b381b36052b341a341b0415041a531403143baa1b454b1b341
private theorem box19941_28_gram462_checked : box19941_28_gram462.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram460_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram462_run (by decide +kernel)

def box19941_28_gram460 : Tree 12 := .split 4 0xa24343b1b051b731 4 11 (51324154950001) box19941_28_gram461 box19941_28_gram462
private theorem box19941_28_gram460_checked : box19941_28_gram460.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram459_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram460_run box19941_28_gram460_left_eq box19941_28_gram460_right_eq box19941_28_gram461_checked box19941_28_gram462_checked

private def box19941_28_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram459_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram463_run0 : Option (Grid 12) := box19941_28_gram463_run0Rows.map Grid.ofRows
private theorem box19941_28_gram463_run0_eq : (box19941_28_gram459_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram463_run0 := by decide +kernel

private theorem box19941_28_gram463_run : box19941_28_gram459_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram463_run0 :=
  box19941_28_gram463_run0_eq

def box19941_28_gram463 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram463_checked : box19941_28_gram463.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram459_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram463_run (by decide +kernel)

def box19941_28_gram459 : Tree 12 := .split 2 0x423143b1 1 11 (149750625858708) box19941_28_gram460 box19941_28_gram463
private theorem box19941_28_gram459_checked : box19941_28_gram459.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram458_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram459_run box19941_28_gram459_left_eq box19941_28_gram459_right_eq box19941_28_gram460_checked box19941_28_gram463_checked

private def box19941_28_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram458_right.bind (run row19941Orientation.signs 4 0x4351b251b15354b1))).map Grid.toRows)
private def box19941_28_gram464_run0 : Option (Grid 12) := box19941_28_gram464_run0Rows.map Grid.ofRows
private theorem box19941_28_gram464_run0_eq : (box19941_28_gram458_right.bind (run row19941Orientation.signs 4 0x4351b251b15354b1)) = box19941_28_gram464_run0 := by decide +kernel

private theorem box19941_28_gram464_run : box19941_28_gram458_right.bind (run row19941Orientation.signs 4 0x4351b251b15354b1) = box19941_28_gram464_run0 :=
  box19941_28_gram464_run0_eq

private def box19941_28_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram464_run0 0 0 1 11 (148154310265884) false).map Grid.toRows)
private def box19941_28_gram464_left : Option (Grid 12) := box19941_28_gram464_leftRows.map Grid.ofRows
private theorem box19941_28_gram464_left_eq : splitChild? row19941Orientation.signs box19941_28_gram464_run0 0 0 1 11 (148154310265884) false = box19941_28_gram464_left := by decide +kernel

private def box19941_28_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram464_run0 0 0 1 11 (148154310265884) true).map Grid.toRows)
private def box19941_28_gram464_right : Option (Grid 12) := box19941_28_gram464_rightRows.map Grid.ofRows
private theorem box19941_28_gram464_right_eq : splitChild? row19941Orientation.signs box19941_28_gram464_run0 0 0 1 11 (148154310265884) true = box19941_28_gram464_right := by decide +kernel

private def box19941_28_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram464_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3a5b381b3b253615265326381b34143ba6183615265326381b34143ba81b36183615265326381b34181b361834351b341a3b7a5b481b354b143b1b051b341b731))).map Grid.toRows)
private def box19941_28_gram465_run0 : Option (Grid 12) := box19941_28_gram465_run0Rows.map Grid.ofRows
private theorem box19941_28_gram465_run0_eq : (box19941_28_gram464_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3a5b381b3b253615265326381b34143ba6183615265326381b34143ba81b36183615265326381b34181b361834351b341a3b7a5b481b354b143b1b051b341b731)) = box19941_28_gram465_run0 := by decide +kernel

private def box19941_28_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram465_run0.bind (run row19941Orientation.signs 25 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3))).map Grid.toRows)
private def box19941_28_gram465_run32 : Option (Grid 12) := box19941_28_gram465_run32Rows.map Grid.ofRows
private theorem box19941_28_gram465_run32_eq : (box19941_28_gram465_run0.bind (run row19941Orientation.signs 25 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3)) = box19941_28_gram465_run32 := by decide +kernel

private theorem box19941_28_gram465_run : box19941_28_gram464_left.bind (run row19941Orientation.signs 57 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3a5b381b3b253615265326381b34143ba6183615265326381b34143ba81b36183615265326381b34181b361834351b341a3b7a5b481b354b143b1b051b341b731) = box19941_28_gram465_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3a5b381b3b253615265326381b34143ba6183615265326381b34143ba81b36183615265326381b34181b361834351b341a3b7a5b481b354b143b1b051b341b731 box19941_28_gram465_run0_eq (box19941_28_gram465_run32_eq)

private def box19941_28_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram465_run32 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram465_left : Option (Grid 12) := box19941_28_gram465_leftRows.map Grid.ofRows
private theorem box19941_28_gram465_left_eq : splitChild? row19941Orientation.signs box19941_28_gram465_run32 0 0 4 11 (96415740332583) false = box19941_28_gram465_left := by decide +kernel

private def box19941_28_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram465_run32 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram465_right : Option (Grid 12) := box19941_28_gram465_rightRows.map Grid.ofRows
private theorem box19941_28_gram465_right_eq : splitChild? row19941Orientation.signs box19941_28_gram465_run32 0 0 4 11 (96415740332583) true = box19941_28_gram465_right := by decide +kernel

private def box19941_28_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram465_left.bind (run row19941Orientation.signs 27 0xa043a36263ba63a7a365a5b3a2b3a263b653a653b2536532b34143ba63b8a276a6b3a5b3b6537261b341a34143ba61b5a1b4653243b1))).map Grid.toRows)
private def box19941_28_gram466_run0 : Option (Grid 12) := box19941_28_gram466_run0Rows.map Grid.ofRows
private theorem box19941_28_gram466_run0_eq : (box19941_28_gram465_left.bind (run row19941Orientation.signs 27 0xa043a36263ba63a7a365a5b3a2b3a263b653a653b2536532b34143ba63b8a276a6b3a5b3b6537261b341a34143ba61b5a1b4653243b1)) = box19941_28_gram466_run0 := by decide +kernel

private theorem box19941_28_gram466_run : box19941_28_gram465_left.bind (run row19941Orientation.signs 27 0xa043a36263ba63a7a365a5b3a2b3a263b653a653b2536532b34143ba63b8a276a6b3a5b3b6537261b341a34143ba61b5a1b4653243b1) = box19941_28_gram466_run0 :=
  box19941_28_gram466_run0_eq

def box19941_28_gram466 : Tree 12 := .close 27 0xa043a36263ba63a7a365a5b3a2b3a263b653a653b2536532b34143ba63b8a276a6b3a5b3b6537261b341a34143ba61b5a1b4653243b1
private theorem box19941_28_gram466_checked : box19941_28_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram465_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram466_run (by decide +kernel)

private def box19941_28_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram465_right.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b031403143ba63b8a3b761b561b49174b263b653653264b19781b34163b861b560b491a4b974a974b65365324351403174ba43ba63b8a9b4a1b461b4b653653264b154b1))).map Grid.toRows)
private def box19941_28_gram467_run0 : Option (Grid 12) := box19941_28_gram467_run0Rows.map Grid.ofRows
private theorem box19941_28_gram467_run0_eq : (box19941_28_gram465_right.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b031403143ba63b8a3b761b561b49174b263b653653264b19781b34163b861b560b491a4b974a974b65365324351403174ba43ba63b8a9b4a1b461b4b653653264b154b1)) = box19941_28_gram467_run0 := by decide +kernel

private def box19941_28_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram467_run0.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b0314031))).map Grid.toRows)
private def box19941_28_gram467_run32 : Option (Grid 12) := box19941_28_gram467_run32Rows.map Grid.ofRows
private theorem box19941_28_gram467_run32_eq : (box19941_28_gram467_run0.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b0314031)) = box19941_28_gram467_run32 := by decide +kernel

private def box19941_28_gram467_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram467_run32.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497))).map Grid.toRows)
private def box19941_28_gram467_run64 : Option (Grid 12) := box19941_28_gram467_run64Rows.map Grid.ofRows
private theorem box19941_28_gram467_run64_eq : (box19941_28_gram467_run32.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497)) = box19941_28_gram467_run64 := by decide +kernel

private def box19941_28_gram467_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram467_run64.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653))).map Grid.toRows)
private def box19941_28_gram467_run96 : Option (Grid 12) := box19941_28_gram467_run96Rows.map Grid.ofRows
private theorem box19941_28_gram467_run96_eq : (box19941_28_gram467_run64.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653)) = box19941_28_gram467_run96 := by decide +kernel

private def box19941_28_gram467_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram467_run96.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b8))).map Grid.toRows)
private def box19941_28_gram467_run128 : Option (Grid 12) := box19941_28_gram467_run128Rows.map Grid.ofRows
private theorem box19941_28_gram467_run128_eq : (box19941_28_gram467_run96.bind (run row19941Orientation.signs 32 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b8)) = box19941_28_gram467_run128 := by decide +kernel

private def box19941_28_gram467_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram467_run128.bind (run row19941Orientation.signs 4 0x704343a2a362a632))).map Grid.toRows)
private def box19941_28_gram467_run160 : Option (Grid 12) := box19941_28_gram467_run160Rows.map Grid.ofRows
private theorem box19941_28_gram467_run160_eq : (box19941_28_gram467_run128.bind (run row19941Orientation.signs 4 0x704343a2a362a632)) = box19941_28_gram467_run160 := by decide +kernel

private theorem box19941_28_gram467_run : box19941_28_gram465_right.bind (run row19941Orientation.signs 164 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b031403143ba63b8a3b761b561b49174b263b653653264b19781b34163b861b560b491a4b974a974b65365324351403174ba43ba63b8a9b4a1b461b4b653653264b154b1) = box19941_28_gram467_run160 :=
  run_from_eq row19941Orientation.signs 32 132 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b031403143ba63b8a3b761b561b49174b263b653653264b19781b34163b861b560b491a4b974a974b65365324351403174ba43ba63b8a9b4a1b461b4b653653264b154b1 box19941_28_gram467_run0_eq (run_from_eq row19941Orientation.signs 32 100 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b0314031 box19941_28_gram467_run32_eq (run_from_eq row19941Orientation.signs 32 68 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497 box19941_28_gram467_run64_eq (run_from_eq row19941Orientation.signs 32 36 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653 box19941_28_gram467_run96_eq (run_from_eq row19941Orientation.signs 32 4 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b8 box19941_28_gram467_run128_eq (box19941_28_gram467_run160_eq)))))

def box19941_28_gram467 : Tree 12 := .close 164 0x704343a2a362a63242b1435140312130321063ba43ba63b8a2964296219661b5a36561b470949174a6b3a5b3a2b3b653b253536290626052a532653264b1502197402130321063b86497a296219661b561b49174a2b3b65390626052a632653264b1502192b097402130321063b86497a296219661b561b460b4709491749074a6b3a2b3b263b653b25390626052653264b19761502192b02130321063b86497219661b561b460b491749074b263b653b25390626052653264b19761502192b02130321063b86497a296219661b561b460b49174b653b2539062653264b1976192b02130321063b861b561b460b491749074b263b6539062653264b192b1908197619041b031403143ba63b8a3b761b561b49174b263b653653264b19781b34163b861b560b491a4b974a974b65365324351403174ba43ba63b8a9b4a1b461b4b653653264b154b1
private theorem box19941_28_gram467_checked : box19941_28_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram465_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram467_run (by decide +kernel)

def box19941_28_gram465 : Tree 12 := .split 57 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7b653a653653263b8b6326381b67187b3a5b381b3b253615265326381b34143ba6183615265326381b34143ba81b36183615265326381b34181b361834351b341a3b7a5b481b354b143b1b051b341b731 4 11 (96415740332583) box19941_28_gram466 box19941_28_gram467
private theorem box19941_28_gram465_checked : box19941_28_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram464_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram465_run box19941_28_gram465_left_eq box19941_28_gram465_right_eq box19941_28_gram466_checked box19941_28_gram467_checked

private def box19941_28_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram464_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_28_gram468_run0 : Option (Grid 12) := box19941_28_gram468_run0Rows.map Grid.ofRows
private theorem box19941_28_gram468_run0_eq : (box19941_28_gram464_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_28_gram468_run0 := by decide +kernel

private theorem box19941_28_gram468_run : box19941_28_gram464_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_28_gram468_run0 :=
  box19941_28_gram468_run0_eq

def box19941_28_gram468 : Tree 12 := .close 1 0xb031
private theorem box19941_28_gram468_checked : box19941_28_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram464_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram468_run (by decide +kernel)

def box19941_28_gram464 : Tree 12 := .split 4 0x4351b251b15354b1 1 11 (148154310265884) box19941_28_gram465 box19941_28_gram468
private theorem box19941_28_gram464_checked : box19941_28_gram464.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram458_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram464_run box19941_28_gram464_left_eq box19941_28_gram464_right_eq box19941_28_gram465_checked box19941_28_gram468_checked

def box19941_28_gram458 : Tree 12 := .split 0 0x0 4 11 (73869947641292) box19941_28_gram459 box19941_28_gram464
private theorem box19941_28_gram458_checked : box19941_28_gram458.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram457_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram458_run box19941_28_gram458_left_eq box19941_28_gram458_right_eq box19941_28_gram459_checked box19941_28_gram464_checked

private def box19941_28_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram457_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_28_gram469_run0 : Option (Grid 12) := box19941_28_gram469_run0Rows.map Grid.ofRows
private theorem box19941_28_gram469_run0_eq : (box19941_28_gram457_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_28_gram469_run0 := by decide +kernel

private theorem box19941_28_gram469_run : box19941_28_gram457_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_28_gram469_run0 :=
  box19941_28_gram469_run0_eq

private def box19941_28_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram469_run0 0 0 1 11 (164053118406456) false).map Grid.toRows)
private def box19941_28_gram469_left : Option (Grid 12) := box19941_28_gram469_leftRows.map Grid.ofRows
private theorem box19941_28_gram469_left_eq : splitChild? row19941Orientation.signs box19941_28_gram469_run0 0 0 1 11 (164053118406456) false = box19941_28_gram469_left := by decide +kernel

private def box19941_28_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram469_run0 0 0 1 11 (164053118406456) true).map Grid.toRows)
private def box19941_28_gram469_right : Option (Grid 12) := box19941_28_gram469_rightRows.map Grid.ofRows
private theorem box19941_28_gram469_right_eq : splitChild? row19941Orientation.signs box19941_28_gram469_run0 0 0 1 11 (164053118406456) true = box19941_28_gram469_right := by decide +kernel

private def box19941_28_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram469_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_28_gram470_run0 : Option (Grid 12) := box19941_28_gram470_run0Rows.map Grid.ofRows
private theorem box19941_28_gram470_run0_eq : (box19941_28_gram469_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_28_gram470_run0 := by decide +kernel

private theorem box19941_28_gram470_run : box19941_28_gram469_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_28_gram470_run0 :=
  box19941_28_gram470_run0_eq

private def box19941_28_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram470_run0 0 0 4 11 (73869947641292) false).map Grid.toRows)
private def box19941_28_gram470_left : Option (Grid 12) := box19941_28_gram470_leftRows.map Grid.ofRows
private theorem box19941_28_gram470_left_eq : splitChild? row19941Orientation.signs box19941_28_gram470_run0 0 0 4 11 (73869947641292) false = box19941_28_gram470_left := by decide +kernel

private def box19941_28_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram470_run0 0 0 4 11 (73869947641292) true).map Grid.toRows)
private def box19941_28_gram470_right : Option (Grid 12) := box19941_28_gram470_rightRows.map Grid.ofRows
private theorem box19941_28_gram470_right_eq : splitChild? row19941Orientation.signs box19941_28_gram470_run0 0 0 4 11 (73869947641292) true = box19941_28_gram470_right := by decide +kernel

private def box19941_28_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram470_left.bind (run row19941Orientation.signs 32 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341504154316520632075ba54ba43bab4a5b3a5b754a5b3b7a374536052a53243517541a3415041403143b5b35454b3a2b3a243a341a531423143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_28_gram471_run0 : Option (Grid 12) := box19941_28_gram471_run0Rows.map Grid.ofRows
private theorem box19941_28_gram471_run0_eq : (box19941_28_gram470_left.bind (run row19941Orientation.signs 32 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341504154316520632075ba54ba43bab4a5b3a5b754a5b3b7a374536052a53243517541a3415041403143b5b35454b3a2b3a243a341a531423143ba43b5a1b454b1)) = box19941_28_gram471_run0 := by decide +kernel

private def box19941_28_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram471_run0.bind (run row19941Orientation.signs 28 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341))).map Grid.toRows)
private def box19941_28_gram471_run32 : Option (Grid 12) := box19941_28_gram471_run32Rows.map Grid.ofRows
private theorem box19941_28_gram471_run32_eq : (box19941_28_gram471_run0.bind (run row19941Orientation.signs 28 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341)) = box19941_28_gram471_run32 := by decide +kernel

private theorem box19941_28_gram471_run : box19941_28_gram470_left.bind (run row19941Orientation.signs 60 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341504154316520632075ba54ba43bab4a5b3a5b754a5b3b7a374536052a53243517541a3415041403143b5b35454b3a2b3a243a341a531423143ba43b5a1b454b1) = box19941_28_gram471_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341504154316520632075ba54ba43bab4a5b3a5b754a5b3b7a374536052a53243517541a3415041403143b5b35454b3a2b3a243a341a531423143ba43b5a1b454b1 box19941_28_gram471_run0_eq (box19941_28_gram471_run32_eq)

def box19941_28_gram471 : Tree 12 := .close 60 0x31a5a1b4a5b3b453536243515341a53154316320321054ba53ba43ba65a763a7b4a5b3a5a1b4a5b3b4a3a653215360526532a35143515341504154316520632075ba54ba43bab4a5b3a5b754a5b3b7a374536052a53243517541a3415041403143b5b35454b3a2b3a243a341a531423143ba43b5a1b454b1
private theorem box19941_28_gram471_checked : box19941_28_gram471.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram470_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram471_run (by decide +kernel)

private def box19941_28_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram470_right.bind (run row19941Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box19941_28_gram472_run0 : Option (Grid 12) := box19941_28_gram472_run0Rows.map Grid.ofRows
private theorem box19941_28_gram472_run0_eq : (box19941_28_gram470_right.bind (run row19941Orientation.signs 1 0xa2b5)) = box19941_28_gram472_run0 := by decide +kernel

private theorem box19941_28_gram472_run : box19941_28_gram470_right.bind (run row19941Orientation.signs 1 0xa2b5) = box19941_28_gram472_run0 :=
  box19941_28_gram472_run0_eq

private def box19941_28_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram472_run0 0 0 3 11 (-53838250289613) false).map Grid.toRows)
private def box19941_28_gram472_left : Option (Grid 12) := box19941_28_gram472_leftRows.map Grid.ofRows
private theorem box19941_28_gram472_left_eq : splitChild? row19941Orientation.signs box19941_28_gram472_run0 0 0 3 11 (-53838250289613) false = box19941_28_gram472_left := by decide +kernel

private def box19941_28_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram472_run0 0 0 3 11 (-53838250289613) true).map Grid.toRows)
private def box19941_28_gram472_right : Option (Grid 12) := box19941_28_gram472_rightRows.map Grid.ofRows
private theorem box19941_28_gram472_right_eq : splitChild? row19941Orientation.signs box19941_28_gram472_run0 0 0 3 11 (-53838250289613) true = box19941_28_gram472_right := by decide +kernel

private def box19941_28_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram472_left.bind (run row19941Orientation.signs 2 0x43ba81b3))).map Grid.toRows)
private def box19941_28_gram473_run0 : Option (Grid 12) := box19941_28_gram473_run0Rows.map Grid.ofRows
private theorem box19941_28_gram473_run0_eq : (box19941_28_gram472_left.bind (run row19941Orientation.signs 2 0x43ba81b3)) = box19941_28_gram473_run0 := by decide +kernel

private theorem box19941_28_gram473_run : box19941_28_gram472_left.bind (run row19941Orientation.signs 2 0x43ba81b3) = box19941_28_gram473_run0 :=
  box19941_28_gram473_run0_eq

private def box19941_28_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram473_run0 0 0 1 11 (141507325715165) false).map Grid.toRows)
private def box19941_28_gram473_left : Option (Grid 12) := box19941_28_gram473_leftRows.map Grid.ofRows
private theorem box19941_28_gram473_left_eq : splitChild? row19941Orientation.signs box19941_28_gram473_run0 0 0 1 11 (141507325715165) false = box19941_28_gram473_left := by decide +kernel

private def box19941_28_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram473_run0 0 0 1 11 (141507325715165) true).map Grid.toRows)
private def box19941_28_gram473_right : Option (Grid 12) := box19941_28_gram473_rightRows.map Grid.ofRows
private theorem box19941_28_gram473_right_eq : splitChild? row19941Orientation.signs box19941_28_gram473_run0 0 0 1 11 (141507325715165) true = box19941_28_gram473_right := by decide +kernel

private def box19941_28_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram473_left.bind (run row19941Orientation.signs 7 0xb73070817541a5b454b1b051b731))).map Grid.toRows)
private def box19941_28_gram474_run0 : Option (Grid 12) := box19941_28_gram474_run0Rows.map Grid.ofRows
private theorem box19941_28_gram474_run0_eq : (box19941_28_gram473_left.bind (run row19941Orientation.signs 7 0xb73070817541a5b454b1b051b731)) = box19941_28_gram474_run0 := by decide +kernel

private theorem box19941_28_gram474_run : box19941_28_gram473_left.bind (run row19941Orientation.signs 7 0xb73070817541a5b454b1b051b731) = box19941_28_gram474_run0 :=
  box19941_28_gram474_run0_eq

private def box19941_28_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram474_run0 0 0 4 11 (96415740332583) false).map Grid.toRows)
private def box19941_28_gram474_left : Option (Grid 12) := box19941_28_gram474_leftRows.map Grid.ofRows
private theorem box19941_28_gram474_left_eq : splitChild? row19941Orientation.signs box19941_28_gram474_run0 0 0 4 11 (96415740332583) false = box19941_28_gram474_left := by decide +kernel

private def box19941_28_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram474_run0 0 0 4 11 (96415740332583) true).map Grid.toRows)
private def box19941_28_gram474_right : Option (Grid 12) := box19941_28_gram474_rightRows.map Grid.ofRows
private theorem box19941_28_gram474_right_eq : splitChild? row19941Orientation.signs box19941_28_gram474_run0 0 0 4 11 (96415740332583) true = box19941_28_gram474_right := by decide +kernel

private def box19941_28_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram474_left.bind (run row19941Orientation.signs 31 0x74ba70b4a5b36532a351b730632074ba70b4a5b36052b73074ba70b46571a341b04150414031b730612074ba60524351b0415041403143b043baa1b454b1))).map Grid.toRows)
private def box19941_28_gram475_run0 : Option (Grid 12) := box19941_28_gram475_run0Rows.map Grid.ofRows
private theorem box19941_28_gram475_run0_eq : (box19941_28_gram474_left.bind (run row19941Orientation.signs 31 0x74ba70b4a5b36532a351b730632074ba70b4a5b36052b73074ba70b46571a341b04150414031b730612074ba60524351b0415041403143b043baa1b454b1)) = box19941_28_gram475_run0 := by decide +kernel

private theorem box19941_28_gram475_run : box19941_28_gram474_left.bind (run row19941Orientation.signs 31 0x74ba70b4a5b36532a351b730632074ba70b4a5b36052b73074ba70b46571a341b04150414031b730612074ba60524351b0415041403143b043baa1b454b1) = box19941_28_gram475_run0 :=
  box19941_28_gram475_run0_eq

private def box19941_28_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram475_run0 0 0 3 11 (-66368194305065) false).map Grid.toRows)
private def box19941_28_gram475_left : Option (Grid 12) := box19941_28_gram475_leftRows.map Grid.ofRows
private theorem box19941_28_gram475_left_eq : splitChild? row19941Orientation.signs box19941_28_gram475_run0 0 0 3 11 (-66368194305065) false = box19941_28_gram475_left := by decide +kernel

private def box19941_28_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram475_run0 0 0 3 11 (-66368194305065) true).map Grid.toRows)
private def box19941_28_gram475_right : Option (Grid 12) := box19941_28_gram475_rightRows.map Grid.ofRows
private theorem box19941_28_gram475_right_eq : splitChild? row19941Orientation.signs box19941_28_gram475_run0 0 0 3 11 (-66368194305065) true = box19941_28_gram475_right := by decide +kernel

private def box19941_28_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram475_left.bind (run row19941Orientation.signs 15 0x74baa5b3b7a3a351b7306320a5b36052a351b0415041403143baa5b3b253))).map Grid.toRows)
private def box19941_28_gram476_run0 : Option (Grid 12) := box19941_28_gram476_run0Rows.map Grid.ofRows
private theorem box19941_28_gram476_run0_eq : (box19941_28_gram475_left.bind (run row19941Orientation.signs 15 0x74baa5b3b7a3a351b7306320a5b36052a351b0415041403143baa5b3b253)) = box19941_28_gram476_run0 := by decide +kernel

private theorem box19941_28_gram476_run : box19941_28_gram475_left.bind (run row19941Orientation.signs 15 0x74baa5b3b7a3a351b7306320a5b36052a351b0415041403143baa5b3b253) = box19941_28_gram476_run0 :=
  box19941_28_gram476_run0_eq

private def box19941_28_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram476_run0 0 0 1 11 (130234429369519) false).map Grid.toRows)
private def box19941_28_gram476_left : Option (Grid 12) := box19941_28_gram476_leftRows.map Grid.ofRows
private theorem box19941_28_gram476_left_eq : splitChild? row19941Orientation.signs box19941_28_gram476_run0 0 0 1 11 (130234429369519) false = box19941_28_gram476_left := by decide +kernel

private def box19941_28_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram476_run0 0 0 1 11 (130234429369519) true).map Grid.toRows)
private def box19941_28_gram476_right : Option (Grid 12) := box19941_28_gram476_rightRows.map Grid.ofRows
private theorem box19941_28_gram476_right_eq : splitChild? row19941Orientation.signs box19941_28_gram476_run0 0 0 1 11 (130234429369519) true = box19941_28_gram476_right := by decide +kernel

private def box19941_28_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram476_left.bind (run row19941Orientation.signs 27 0x536263b0321063b8b6a765a721b575b4a5b3b7a3a653b25353626052b632b671a35153415041b730213063206120321021b554b1b051))).map Grid.toRows)
private def box19941_28_gram477_run0 : Option (Grid 12) := box19941_28_gram477_run0Rows.map Grid.ofRows
private theorem box19941_28_gram477_run0_eq : (box19941_28_gram476_left.bind (run row19941Orientation.signs 27 0x536263b0321063b8b6a765a721b575b4a5b3b7a3a653b25353626052b632b671a35153415041b730213063206120321021b554b1b051)) = box19941_28_gram477_run0 := by decide +kernel

private theorem box19941_28_gram477_run : box19941_28_gram476_left.bind (run row19941Orientation.signs 27 0x536263b0321063b8b6a765a721b575b4a5b3b7a3a653b25353626052b632b671a35153415041b730213063206120321021b554b1b051) = box19941_28_gram477_run0 :=
  box19941_28_gram477_run0_eq

def box19941_28_gram477 : Tree 12 := .close 27 0x536263b0321063b8b6a765a721b575b4a5b3b7a3a653b25353626052b632b671a35153415041b730213063206120321021b554b1b051
private theorem box19941_28_gram477_checked : box19941_28_gram477.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram476_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram477_run (by decide +kernel)

private def box19941_28_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram476_right.bind (run row19941Orientation.signs 23 0x53626381534132b0618043ba86a765a775b487b3a5b381b3b7a3a653b253605254b153b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_28_gram478_run0 : Option (Grid 12) := box19941_28_gram478_run0Rows.map Grid.ofRows
private theorem box19941_28_gram478_run0_eq : (box19941_28_gram476_right.bind (run row19941Orientation.signs 23 0x53626381534132b0618043ba86a765a775b487b3a5b381b3b7a3a653b253605254b153b150b1b051b341b041b731)) = box19941_28_gram478_run0 := by decide +kernel

private theorem box19941_28_gram478_run : box19941_28_gram476_right.bind (run row19941Orientation.signs 23 0x53626381534132b0618043ba86a765a775b487b3a5b381b3b7a3a653b253605254b153b150b1b051b341b041b731) = box19941_28_gram478_run0 :=
  box19941_28_gram478_run0_eq

def box19941_28_gram478 : Tree 12 := .close 23 0x53626381534132b0618043ba86a765a775b487b3a5b381b3b7a3a653b253605254b153b150b1b051b341b041b731
private theorem box19941_28_gram478_checked : box19941_28_gram478.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram476_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram478_run (by decide +kernel)

def box19941_28_gram476 : Tree 12 := .split 15 0x74baa5b3b7a3a351b7306320a5b36052a351b0415041403143baa5b3b253 1 11 (130234429369519) box19941_28_gram477 box19941_28_gram478
private theorem box19941_28_gram476_checked : box19941_28_gram476.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram475_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram476_run box19941_28_gram476_left_eq box19941_28_gram476_right_eq box19941_28_gram477_checked box19941_28_gram478_checked

private def box19941_28_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram475_right.bind (run row19941Orientation.signs 20 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3a653b2536052a3415041403143b0b730))).map Grid.toRows)
private def box19941_28_gram479_run0 : Option (Grid 12) := box19941_28_gram479_run0Rows.map Grid.ofRows
private theorem box19941_28_gram479_run0_eq : (box19941_28_gram475_right.bind (run row19941Orientation.signs 20 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3a653b2536052a3415041403143b0b730)) = box19941_28_gram479_run0 := by decide +kernel

private theorem box19941_28_gram479_run : box19941_28_gram475_right.bind (run row19941Orientation.signs 20 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3a653b2536052a3415041403143b0b730) = box19941_28_gram479_run0 :=
  box19941_28_gram479_run0_eq

def box19941_28_gram479 : Tree 12 := .close 20 0x5362534154316320321054ba43ba65a721b575b4a5b3b7a3a653b2536052a3415041403143b0b730
private theorem box19941_28_gram479_checked : box19941_28_gram479.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram475_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram479_run (by decide +kernel)

def box19941_28_gram475 : Tree 12 := .split 31 0x74ba70b4a5b36532a351b730632074ba70b4a5b36052b73074ba70b46571a341b04150414031b730612074ba60524351b0415041403143b043baa1b454b1 3 11 (-66368194305065) box19941_28_gram476 box19941_28_gram479
private theorem box19941_28_gram475_checked : box19941_28_gram475.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram474_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram475_run box19941_28_gram475_left_eq box19941_28_gram475_right_eq box19941_28_gram476_checked box19941_28_gram479_checked

private def box19941_28_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram474_right.bind (run row19941Orientation.signs 7 0x74bab73070b4a354435174baa1b4))).map Grid.toRows)
private def box19941_28_gram480_run0 : Option (Grid 12) := box19941_28_gram480_run0Rows.map Grid.ofRows
private theorem box19941_28_gram480_run0_eq : (box19941_28_gram474_right.bind (run row19941Orientation.signs 7 0x74bab73070b4a354435174baa1b4)) = box19941_28_gram480_run0 := by decide +kernel

private theorem box19941_28_gram480_run : box19941_28_gram474_right.bind (run row19941Orientation.signs 7 0x74bab73070b4a354435174baa1b4) = box19941_28_gram480_run0 :=
  box19941_28_gram480_run0_eq

private def box19941_28_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram480_run0 0 0 3 11 (-66368194305065) false).map Grid.toRows)
private def box19941_28_gram480_left : Option (Grid 12) := box19941_28_gram480_leftRows.map Grid.ofRows
private theorem box19941_28_gram480_left_eq : splitChild? row19941Orientation.signs box19941_28_gram480_run0 0 0 3 11 (-66368194305065) false = box19941_28_gram480_left := by decide +kernel

private def box19941_28_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram480_run0 0 0 3 11 (-66368194305065) true).map Grid.toRows)
private def box19941_28_gram480_right : Option (Grid 12) := box19941_28_gram480_rightRows.map Grid.ofRows
private theorem box19941_28_gram480_right_eq : splitChild? row19941Orientation.signs box19941_28_gram480_run0 0 0 3 11 (-66368194305065) true = box19941_28_gram480_right := by decide +kernel

private def box19941_28_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram480_left.bind (run row19941Orientation.signs 5 0x74bab74174bab253b741))).map Grid.toRows)
private def box19941_28_gram481_run0 : Option (Grid 12) := box19941_28_gram481_run0Rows.map Grid.ofRows
private theorem box19941_28_gram481_run0_eq : (box19941_28_gram480_left.bind (run row19941Orientation.signs 5 0x74bab74174bab253b741)) = box19941_28_gram481_run0 := by decide +kernel

private theorem box19941_28_gram481_run : box19941_28_gram480_left.bind (run row19941Orientation.signs 5 0x74bab74174bab253b741) = box19941_28_gram481_run0 :=
  box19941_28_gram481_run0_eq

private def box19941_28_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram481_run0 0 0 1 11 (130234429369519) false).map Grid.toRows)
private def box19941_28_gram481_left : Option (Grid 12) := box19941_28_gram481_leftRows.map Grid.ofRows
private theorem box19941_28_gram481_left_eq : splitChild? row19941Orientation.signs box19941_28_gram481_run0 0 0 1 11 (130234429369519) false = box19941_28_gram481_left := by decide +kernel

private def box19941_28_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram481_run0 0 0 1 11 (130234429369519) true).map Grid.toRows)
private def box19941_28_gram481_right : Option (Grid 12) := box19941_28_gram481_rightRows.map Grid.ofRows
private theorem box19941_28_gram481_right_eq : splitChild? row19941Orientation.signs box19941_28_gram481_run0 0 0 1 11 (130234429369519) true = box19941_28_gram481_right := by decide +kernel

private def box19941_28_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram481_left.bind (run row19941Orientation.signs 32 0x32baa2767294a354a5b3a2b392b39783a653b25372535362653242b1435175312130321074ba93b863b821b5b974a35487b3a5b3b25353626532a5b1b6714351b74121306120321074ba63b821b5a35454b1b671b741))).map Grid.toRows)
private def box19941_28_gram482_run0 : Option (Grid 12) := box19941_28_gram482_run0Rows.map Grid.ofRows
private theorem box19941_28_gram482_run0_eq : (box19941_28_gram481_left.bind (run row19941Orientation.signs 32 0x32baa2767294a354a5b3a2b392b39783a653b25372535362653242b1435175312130321074ba93b863b821b5b974a35487b3a5b3b25353626532a5b1b6714351b74121306120321074ba63b821b5a35454b1b671b741)) = box19941_28_gram482_run0 := by decide +kernel

private def box19941_28_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram482_run0.bind (run row19941Orientation.signs 11 0x32baa2767294a354a5b3a2b392b39783a653b2537253))).map Grid.toRows)
private def box19941_28_gram482_run32 : Option (Grid 12) := box19941_28_gram482_run32Rows.map Grid.ofRows
private theorem box19941_28_gram482_run32_eq : (box19941_28_gram482_run0.bind (run row19941Orientation.signs 11 0x32baa2767294a354a5b3a2b392b39783a653b2537253)) = box19941_28_gram482_run32 := by decide +kernel

private theorem box19941_28_gram482_run : box19941_28_gram481_left.bind (run row19941Orientation.signs 43 0x32baa2767294a354a5b3a2b392b39783a653b25372535362653242b1435175312130321074ba93b863b821b5b974a35487b3a5b3b25353626532a5b1b6714351b74121306120321074ba63b821b5a35454b1b671b741) = box19941_28_gram482_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x32baa2767294a354a5b3a2b392b39783a653b25372535362653242b1435175312130321074ba93b863b821b5b974a35487b3a5b3b25353626532a5b1b6714351b74121306120321074ba63b821b5a35454b1b671b741 box19941_28_gram482_run0_eq (box19941_28_gram482_run32_eq)

def box19941_28_gram482 : Tree 12 := .close 43 0x32baa2767294a354a5b3a2b392b39783a653b25372535362653242b1435175312130321074ba93b863b821b5b974a35487b3a5b3b25353626532a5b1b6714351b74121306120321074ba63b821b5a35454b1b671b741
private theorem box19941_28_gram482_checked : box19941_28_gram482.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram481_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram482_run (by decide +kernel)

private def box19941_28_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram481_right.bind (run row19941Orientation.signs 27 0xa362a63263b0b6a7a354a2b360b3b683a6536052b63265326381435132b0b620a354a5b381b3b25354b153b150b1b671b051b731b031))).map Grid.toRows)
private def box19941_28_gram483_run0 : Option (Grid 12) := box19941_28_gram483_run0Rows.map Grid.ofRows
private theorem box19941_28_gram483_run0_eq : (box19941_28_gram481_right.bind (run row19941Orientation.signs 27 0xa362a63263b0b6a7a354a2b360b3b683a6536052b63265326381435132b0b620a354a5b381b3b25354b153b150b1b671b051b731b031)) = box19941_28_gram483_run0 := by decide +kernel

private theorem box19941_28_gram483_run : box19941_28_gram481_right.bind (run row19941Orientation.signs 27 0xa362a63263b0b6a7a354a2b360b3b683a6536052b63265326381435132b0b620a354a5b381b3b25354b153b150b1b671b051b731b031) = box19941_28_gram483_run0 :=
  box19941_28_gram483_run0_eq

def box19941_28_gram483 : Tree 12 := .close 27 0xa362a63263b0b6a7a354a2b360b3b683a6536052b63265326381435132b0b620a354a5b381b3b25354b153b150b1b671b051b731b031
private theorem box19941_28_gram483_checked : box19941_28_gram483.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram481_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram483_run (by decide +kernel)

def box19941_28_gram481 : Tree 12 := .split 5 0x74bab74174bab253b741 1 11 (130234429369519) box19941_28_gram482 box19941_28_gram483
private theorem box19941_28_gram481_checked : box19941_28_gram481.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram480_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram481_run box19941_28_gram481_left_eq box19941_28_gram481_right_eq box19941_28_gram482_checked box19941_28_gram483_checked

private def box19941_28_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram480_right.bind (run row19941Orientation.signs 32 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320321074ba93b821b5b97487b3a5b392b3b2537253536260526532603250b1b6716571b73021306120321074ba43ba93b863b821b570b4b974b083b253b671b730))).map Grid.toRows)
private def box19941_28_gram484_run0 : Option (Grid 12) := box19941_28_gram484_run0Rows.map Grid.ofRows
private theorem box19941_28_gram484_run0_eq : (box19941_28_gram480_right.bind (run row19941Orientation.signs 32 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320321074ba93b821b5b97487b3a5b392b3b2537253536260526532603250b1b6716571b73021306120321074ba43ba93b863b821b570b4b974b083b253b671b730)) = box19941_28_gram484_run0 := by decide +kernel

private def box19941_28_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram484_run0.bind (run row19941Orientation.signs 16 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320))).map Grid.toRows)
private def box19941_28_gram484_run32 : Option (Grid 12) := box19941_28_gram484_run32Rows.map Grid.ofRows
private theorem box19941_28_gram484_run32_eq : (box19941_28_gram484_run0.bind (run row19941Orientation.signs 16 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320)) = box19941_28_gram484_run32 := by decide +kernel

private theorem box19941_28_gram484_run : box19941_28_gram480_right.bind (run row19941Orientation.signs 48 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320321074ba93b821b5b97487b3a5b392b3b2537253536260526532603250b1b6716571b73021306120321074ba43ba93b863b821b570b4b974b083b253b671b730) = box19941_28_gram484_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320321074ba93b821b5b97487b3a5b392b3b2537253536260526532603250b1b6716571b73021306120321074ba43ba93b863b821b570b4b974b083b253b671b730 box19941_28_gram484_run0_eq (box19941_28_gram484_run32_eq)

def box19941_28_gram484 : Tree 12 := .close 48 0x32baa2767294a6b3a2b39783b683b2535362b63242b1a35142312130b6206320321074ba93b821b5b97487b3a5b392b3b2537253536260526532603250b1b6716571b73021306120321074ba43ba93b863b821b570b4b974b083b253b671b730
private theorem box19941_28_gram484_checked : box19941_28_gram484.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram480_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram484_run (by decide +kernel)

def box19941_28_gram480 : Tree 12 := .split 7 0x74bab73070b4a354435174baa1b4 3 11 (-66368194305065) box19941_28_gram481 box19941_28_gram484
private theorem box19941_28_gram480_checked : box19941_28_gram480.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram474_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram480_run box19941_28_gram480_left_eq box19941_28_gram480_right_eq box19941_28_gram481_checked box19941_28_gram484_checked

def box19941_28_gram474 : Tree 12 := .split 7 0xb73070817541a5b454b1b051b731 4 11 (96415740332583) box19941_28_gram475 box19941_28_gram480
private theorem box19941_28_gram474_checked : box19941_28_gram474.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram473_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram474_run box19941_28_gram474_left_eq box19941_28_gram474_right_eq box19941_28_gram475_checked box19941_28_gram480_checked

private def box19941_28_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram473_right.bind (run row19941Orientation.signs 24 0xb3a7a365a5b3a65365326381a354a5b381b3618361526532a5b163814351b341a34143baa1b481b354b143b1b341b731))).map Grid.toRows)
private def box19941_28_gram485_run0 : Option (Grid 12) := box19941_28_gram485_run0Rows.map Grid.ofRows
private theorem box19941_28_gram485_run0_eq : (box19941_28_gram473_right.bind (run row19941Orientation.signs 24 0xb3a7a365a5b3a65365326381a354a5b381b3618361526532a5b163814351b341a34143baa1b481b354b143b1b341b731)) = box19941_28_gram485_run0 := by decide +kernel

private theorem box19941_28_gram485_run : box19941_28_gram473_right.bind (run row19941Orientation.signs 24 0xb3a7a365a5b3a65365326381a354a5b381b3618361526532a5b163814351b341a34143baa1b481b354b143b1b341b731) = box19941_28_gram485_run0 :=
  box19941_28_gram485_run0_eq

def box19941_28_gram485 : Tree 12 := .close 24 0xb3a7a365a5b3a65365326381a354a5b381b3618361526532a5b163814351b341a34143baa1b481b354b143b1b341b731
private theorem box19941_28_gram485_checked : box19941_28_gram485.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram473_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram485_run (by decide +kernel)

def box19941_28_gram473 : Tree 12 := .split 2 0x43ba81b3 1 11 (141507325715165) box19941_28_gram474 box19941_28_gram485
private theorem box19941_28_gram473_checked : box19941_28_gram473.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram472_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram473_run box19941_28_gram473_left_eq box19941_28_gram473_right_eq box19941_28_gram474_checked box19941_28_gram485_checked

private def box19941_28_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram472_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253))).map Grid.toRows)
private def box19941_28_gram486_run0 : Option (Grid 12) := box19941_28_gram486_run0Rows.map Grid.ofRows
private theorem box19941_28_gram486_run0_eq : (box19941_28_gram472_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253)) = box19941_28_gram486_run0 := by decide +kernel

private theorem box19941_28_gram486_run : box19941_28_gram472_right.bind (run row19941Orientation.signs 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253) = box19941_28_gram486_run0 :=
  box19941_28_gram486_run0_eq

def box19941_28_gram486 : Tree 12 := .close 15 0x607363b260b2b671b730b68363b27081b671b72132b081b3b683b083b253
private theorem box19941_28_gram486_checked : box19941_28_gram486.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram472_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram486_run (by decide +kernel)

def box19941_28_gram472 : Tree 12 := .split 1 0xa2b5 3 11 (-53838250289613) box19941_28_gram473 box19941_28_gram486
private theorem box19941_28_gram472_checked : box19941_28_gram472.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram470_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram472_run box19941_28_gram472_left_eq box19941_28_gram472_right_eq box19941_28_gram473_checked box19941_28_gram486_checked

def box19941_28_gram470 : Tree 12 := .split 1 0xb051 4 11 (73869947641292) box19941_28_gram471 box19941_28_gram472
private theorem box19941_28_gram470_checked : box19941_28_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram469_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram470_run box19941_28_gram470_left_eq box19941_28_gram470_right_eq box19941_28_gram471_checked box19941_28_gram472_checked

private def box19941_28_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram469_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_28_gram487_run0 : Option (Grid 12) := box19941_28_gram487_run0Rows.map Grid.ofRows
private theorem box19941_28_gram487_run0_eq : (box19941_28_gram469_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_28_gram487_run0 := by decide +kernel

private theorem box19941_28_gram487_run : box19941_28_gram469_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_28_gram487_run0 :=
  box19941_28_gram487_run0_eq

def box19941_28_gram487 : Tree 12 := .close 1 0xb081
private theorem box19941_28_gram487_checked : box19941_28_gram487.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram469_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram487_run (by decide +kernel)

def box19941_28_gram469 : Tree 12 := .split 2 0xb083b253 1 11 (164053118406456) box19941_28_gram470 box19941_28_gram487
private theorem box19941_28_gram469_checked : box19941_28_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram457_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram469_run box19941_28_gram469_left_eq box19941_28_gram469_right_eq box19941_28_gram470_checked box19941_28_gram487_checked

def box19941_28_gram457 : Tree 12 := .split 0 0x0 3 11 (-78898138320516) box19941_28_gram458 box19941_28_gram469
theorem box19941_28_gram457_checked : box19941_28_gram457.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram456_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram457_run box19941_28_gram457_left_eq box19941_28_gram457_right_eq box19941_28_gram458_checked box19941_28_gram469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
