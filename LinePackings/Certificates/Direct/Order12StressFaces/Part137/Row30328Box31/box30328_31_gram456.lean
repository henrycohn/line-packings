module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram456_run : box30328_31_gram432_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram432_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram432_right

private def box30328_31_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram456_left : Option (Grid 12) := box30328_31_gram456_leftRows.map Grid.ofRows
private theorem box30328_31_gram456_left_eq : splitChild? row30328Orientation.signs box30328_31_gram432_right 0 0 5 7 (-190008291879914) false = box30328_31_gram456_left := by decide +kernel

private def box30328_31_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram456_right : Option (Grid 12) := box30328_31_gram456_rightRows.map Grid.ofRows
private theorem box30328_31_gram456_right_eq : splitChild? row30328Orientation.signs box30328_31_gram432_right 0 0 5 7 (-190008291879914) true = box30328_31_gram456_right := by decide +kernel

private def box30328_31_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram456_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram457_run0 : Option (Grid 12) := box30328_31_gram457_run0Rows.map Grid.ofRows
private theorem box30328_31_gram457_run0_eq : (box30328_31_gram456_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram457_run0 := by decide +kernel

private theorem box30328_31_gram457_run : box30328_31_gram456_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram457_run0 :=
  box30328_31_gram457_run0_eq

def box30328_31_gram457 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram457_checked : box30328_31_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram456_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram457_run (by decide +kernel)

private def box30328_31_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram456_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram458_run0 : Option (Grid 12) := box30328_31_gram458_run0Rows.map Grid.ofRows
private theorem box30328_31_gram458_run0_eq : (box30328_31_gram456_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_31_gram458_run0 := by decide +kernel

private def box30328_31_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram458_run0.bind (run row30328Orientation.signs 16 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051))).map Grid.toRows)
private def box30328_31_gram458_run32 : Option (Grid 12) := box30328_31_gram458_run32Rows.map Grid.ofRows
private theorem box30328_31_gram458_run32_eq : (box30328_31_gram458_run0.bind (run row30328Orientation.signs 16 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051)) = box30328_31_gram458_run32 := by decide +kernel

private theorem box30328_31_gram458_run : box30328_31_gram456_right.bind (run row30328Orientation.signs 48 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_31_gram458_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_31_gram458_run0_eq (box30328_31_gram458_run32_eq)

private def box30328_31_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram458_run32 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram458_left : Option (Grid 12) := box30328_31_gram458_leftRows.map Grid.ofRows
private theorem box30328_31_gram458_left_eq : splitChild? row30328Orientation.signs box30328_31_gram458_run32 0 0 0 5 (153676122173985) false = box30328_31_gram458_left := by decide +kernel

private def box30328_31_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram458_run32 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram458_right : Option (Grid 12) := box30328_31_gram458_rightRows.map Grid.ofRows
private theorem box30328_31_gram458_right_eq : splitChild? row30328Orientation.signs box30328_31_gram458_run32 0 0 0 5 (153676122173985) true = box30328_31_gram458_right := by decide +kernel

private def box30328_31_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram458_left.bind (run row30328Orientation.signs 8 0x637232a0b052a051a1b0b2a0a3702150))).map Grid.toRows)
private def box30328_31_gram459_run0 : Option (Grid 12) := box30328_31_gram459_run0Rows.map Grid.ofRows
private theorem box30328_31_gram459_run0_eq : (box30328_31_gram458_left.bind (run row30328Orientation.signs 8 0x637232a0b052a051a1b0b2a0a3702150)) = box30328_31_gram459_run0 := by decide +kernel

private theorem box30328_31_gram459_run : box30328_31_gram458_left.bind (run row30328Orientation.signs 8 0x637232a0b052a051a1b0b2a0a3702150) = box30328_31_gram459_run0 :=
  box30328_31_gram459_run0_eq

private def box30328_31_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram459_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram459_left : Option (Grid 12) := box30328_31_gram459_leftRows.map Grid.ofRows
private theorem box30328_31_gram459_left_eq : splitChild? row30328Orientation.signs box30328_31_gram459_run0 0 0 0 7 (108857933793623) false = box30328_31_gram459_left := by decide +kernel

private def box30328_31_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram459_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram459_right : Option (Grid 12) := box30328_31_gram459_rightRows.map Grid.ofRows
private theorem box30328_31_gram459_right_eq : splitChild? row30328Orientation.signs box30328_31_gram459_run0 0 0 0 7 (108857933793623) true = box30328_31_gram459_right := by decide +kernel

private theorem box30328_31_gram460_run : box30328_31_gram459_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram459_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram459_left

private def box30328_31_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram459_left 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram460_left : Option (Grid 12) := box30328_31_gram460_leftRows.map Grid.ofRows
private theorem box30328_31_gram460_left_eq : splitChild? row30328Orientation.signs box30328_31_gram459_left 0 0 5 7 (-180163008995152) false = box30328_31_gram460_left := by decide +kernel

private def box30328_31_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram459_left 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram460_right : Option (Grid 12) := box30328_31_gram460_rightRows.map Grid.ofRows
private theorem box30328_31_gram460_right_eq : splitChild? row30328Orientation.signs box30328_31_gram459_left 0 0 5 7 (-180163008995152) true = box30328_31_gram460_right := by decide +kernel

private def box30328_31_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram460_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram461_run0 : Option (Grid 12) := box30328_31_gram461_run0Rows.map Grid.ofRows
private theorem box30328_31_gram461_run0_eq : (box30328_31_gram460_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram461_run0 := by decide +kernel

private theorem box30328_31_gram461_run : box30328_31_gram460_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram461_run0 :=
  box30328_31_gram461_run0_eq

def box30328_31_gram461 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram461_checked : box30328_31_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram461_run (by decide +kernel)

private def box30328_31_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram460_right.bind (run row30328Orientation.signs 26 0x82a0637063b882b6317286a08073a8538753a672605232a0a3b753b7b3706572b3a0b2a072a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram462_run0 : Option (Grid 12) := box30328_31_gram462_run0Rows.map Grid.ofRows
private theorem box30328_31_gram462_run0_eq : (box30328_31_gram460_right.bind (run row30328Orientation.signs 26 0x82a0637063b882b6317286a08073a8538753a672605232a0a3b753b7b3706572b3a0b2a072a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_31_gram462_run0 := by decide +kernel

private theorem box30328_31_gram462_run : box30328_31_gram460_right.bind (run row30328Orientation.signs 26 0x82a0637063b882b6317286a08073a8538753a672605232a0a3b753b7b3706572b3a0b2a072a0a370a8b572b5a0b571a5b0a5ba75) = box30328_31_gram462_run0 :=
  box30328_31_gram462_run0_eq

private def box30328_31_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram462_run0 0 0 0 5 (148073848626440) false).map Grid.toRows)
private def box30328_31_gram462_left : Option (Grid 12) := box30328_31_gram462_leftRows.map Grid.ofRows
private theorem box30328_31_gram462_left_eq : splitChild? row30328Orientation.signs box30328_31_gram462_run0 0 0 0 5 (148073848626440) false = box30328_31_gram462_left := by decide +kernel

private def box30328_31_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram462_run0 0 0 0 5 (148073848626440) true).map Grid.toRows)
private def box30328_31_gram462_right : Option (Grid 12) := box30328_31_gram462_rightRows.map Grid.ofRows
private theorem box30328_31_gram462_right_eq : splitChild? row30328Orientation.signs box30328_31_gram462_run0 0 0 0 5 (148073848626440) true = box30328_31_gram462_right := by decide +kernel

private def box30328_31_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram462_left.bind (run row30328Orientation.signs 32 0x85208276768572858073726386538253538287328532653263b865878276876586538052873265325310321063b882b686538253317063b853b771b086a082a072a0b3703120a2b5a0b5b1a53172b052a05165b065a0a1502150))).map Grid.toRows)
private def box30328_31_gram463_run0 : Option (Grid 12) := box30328_31_gram463_run0Rows.map Grid.ofRows
private theorem box30328_31_gram463_run0_eq : (box30328_31_gram462_left.bind (run row30328Orientation.signs 32 0x85208276768572858073726386538253538287328532653263b865878276876586538052873265325310321063b882b686538253317063b853b771b086a082a072a0b3703120a2b5a0b5b1a53172b052a05165b065a0a1502150)) = box30328_31_gram463_run0 := by decide +kernel

private def box30328_31_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram463_run0.bind (run row30328Orientation.signs 13 0x85208276768572858073726386538253538287328532653263b8))).map Grid.toRows)
private def box30328_31_gram463_run32 : Option (Grid 12) := box30328_31_gram463_run32Rows.map Grid.ofRows
private theorem box30328_31_gram463_run32_eq : (box30328_31_gram463_run0.bind (run row30328Orientation.signs 13 0x85208276768572858073726386538253538287328532653263b8)) = box30328_31_gram463_run32 := by decide +kernel

private theorem box30328_31_gram463_run : box30328_31_gram462_left.bind (run row30328Orientation.signs 45 0x85208276768572858073726386538253538287328532653263b865878276876586538052873265325310321063b882b686538253317063b853b771b086a082a072a0b3703120a2b5a0b5b1a53172b052a05165b065a0a1502150) = box30328_31_gram463_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x85208276768572858073726386538253538287328532653263b865878276876586538052873265325310321063b882b686538253317063b853b771b086a082a072a0b3703120a2b5a0b5b1a53172b052a05165b065a0a1502150 box30328_31_gram463_run0_eq (box30328_31_gram463_run32_eq)

def box30328_31_gram463 : Tree 12 := .close 45 0x85208276768572858073726386538253538287328532653263b865878276876586538052873265325310321063b882b686538253317063b853b771b086a082a072a0b3703120a2b5a0b5b1a53172b052a05165b065a0a1502150
private theorem box30328_31_gram463_checked : box30328_31_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram462_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram463_run (by decide +kernel)

private def box30328_31_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram462_right.bind (run row30328Orientation.signs 32 0x87628250873085208276807386538253538287628052873285326532321063b882b6865382536372653231205310321063b886738753537031707250715031502150))).map Grid.toRows)
private def box30328_31_gram464_run0 : Option (Grid 12) := box30328_31_gram464_run0Rows.map Grid.ofRows
private theorem box30328_31_gram464_run0_eq : (box30328_31_gram462_right.bind (run row30328Orientation.signs 32 0x87628250873085208276807386538253538287628052873285326532321063b882b6865382536372653231205310321063b886738753537031707250715031502150)) = box30328_31_gram464_run0 := by decide +kernel

private def box30328_31_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram464_run0.bind (run row30328Orientation.signs 1 0x8762))).map Grid.toRows)
private def box30328_31_gram464_run32 : Option (Grid 12) := box30328_31_gram464_run32Rows.map Grid.ofRows
private theorem box30328_31_gram464_run32_eq : (box30328_31_gram464_run0.bind (run row30328Orientation.signs 1 0x8762)) = box30328_31_gram464_run32 := by decide +kernel

private theorem box30328_31_gram464_run : box30328_31_gram462_right.bind (run row30328Orientation.signs 33 0x87628250873085208276807386538253538287628052873285326532321063b882b6865382536372653231205310321063b886738753537031707250715031502150) = box30328_31_gram464_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x87628250873085208276807386538253538287628052873285326532321063b882b6865382536372653231205310321063b886738753537031707250715031502150 box30328_31_gram464_run0_eq (box30328_31_gram464_run32_eq)

def box30328_31_gram464 : Tree 12 := .close 33 0x87628250873085208276807386538253538287628052873285326532321063b882b6865382536372653231205310321063b886738753537031707250715031502150
private theorem box30328_31_gram464_checked : box30328_31_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram462_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram464_run (by decide +kernel)

def box30328_31_gram462 : Tree 12 := .split 26 0x82a0637063b882b6317286a08073a8538753a672605232a0a3b753b7b3706572b3a0b2a072a0a370a8b572b5a0b571a5b0a5ba75 0 5 (148073848626440) box30328_31_gram463 box30328_31_gram464
private theorem box30328_31_gram462_checked : box30328_31_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram460_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram462_run box30328_31_gram462_left_eq box30328_31_gram462_right_eq box30328_31_gram463_checked box30328_31_gram464_checked

def box30328_31_gram460 : Tree 12 := .split 0 0x0 5 7 (-180163008995152) box30328_31_gram461 box30328_31_gram462
private theorem box30328_31_gram460_checked : box30328_31_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram460_run box30328_31_gram460_left_eq box30328_31_gram460_right_eq box30328_31_gram461_checked box30328_31_gram462_checked

private def box30328_31_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram459_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram465_run0 : Option (Grid 12) := box30328_31_gram465_run0Rows.map Grid.ofRows
private theorem box30328_31_gram465_run0_eq : (box30328_31_gram459_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram465_run0 := by decide +kernel

private theorem box30328_31_gram465_run : box30328_31_gram459_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram465_run0 :=
  box30328_31_gram465_run0_eq

def box30328_31_gram465 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram465_checked : box30328_31_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram459_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram465_run (by decide +kernel)

def box30328_31_gram459 : Tree 12 := .split 8 0x637232a0b052a051a1b0b2a0a3702150 0 7 (108857933793623) box30328_31_gram460 box30328_31_gram465
private theorem box30328_31_gram459_checked : box30328_31_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram458_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram459_run box30328_31_gram459_left_eq box30328_31_gram459_right_eq box30328_31_gram460_checked box30328_31_gram465_checked

private def box30328_31_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram458_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram466_run0 : Option (Grid 12) := box30328_31_gram466_run0Rows.map Grid.ofRows
private theorem box30328_31_gram466_run0_eq : (box30328_31_gram458_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram466_run0 := by decide +kernel

private theorem box30328_31_gram466_run : box30328_31_gram458_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram466_run0 :=
  box30328_31_gram466_run0_eq

def box30328_31_gram466 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram466_checked : box30328_31_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram458_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram466_run (by decide +kernel)

def box30328_31_gram458 : Tree 12 := .split 48 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (153676122173985) box30328_31_gram459 box30328_31_gram466
private theorem box30328_31_gram458_checked : box30328_31_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram456_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram458_run box30328_31_gram458_left_eq box30328_31_gram458_right_eq box30328_31_gram459_checked box30328_31_gram466_checked

def box30328_31_gram456 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram457 box30328_31_gram458
theorem box30328_31_gram456_checked : box30328_31_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram456_run box30328_31_gram456_left_eq box30328_31_gram456_right_eq box30328_31_gram457_checked box30328_31_gram458_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
