module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box03.Bounds

/-! # Gram checks for row 30312 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_3_gram1_run : box30312_3_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram0_left

private def box30312_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram0_left 0 0 5 11 (-111046945961444) false).map Grid.toRows)
private def box30312_3_gram1_left : Option (Grid 12) := box30312_3_gram1_leftRows.map Grid.ofRows
private theorem box30312_3_gram1_left_eq : splitChild? row30312Orientation.signs box30312_3_gram0_left 0 0 5 11 (-111046945961444) false = box30312_3_gram1_left := by decide +kernel

private def box30312_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram0_left 0 0 5 11 (-111046945961444) true).map Grid.toRows)
private def box30312_3_gram1_right : Option (Grid 12) := box30312_3_gram1_rightRows.map Grid.ofRows
private theorem box30312_3_gram1_right_eq : splitChild? row30312Orientation.signs box30312_3_gram0_left 0 0 5 11 (-111046945961444) true = box30312_3_gram1_right := by decide +kernel

private def box30312_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram1_left.bind (run row30312Orientation.signs 20 0xb1a991b7b1a5ba957195a975a9b1a7b1b5a1ba5191b797b5a1b5b195b5a1b1a991b7b1a5b195ba75))).map Grid.toRows)
private def box30312_3_gram2_run0 : Option (Grid 12) := box30312_3_gram2_run0Rows.map Grid.ofRows
private theorem box30312_3_gram2_run0_eq : (box30312_3_gram1_left.bind (run row30312Orientation.signs 20 0xb1a991b7b1a5ba957195a975a9b1a7b1b5a1ba5191b797b5a1b5b195b5a1b1a991b7b1a5b195ba75)) = box30312_3_gram2_run0 := by decide +kernel

private theorem box30312_3_gram2_run : box30312_3_gram1_left.bind (run row30312Orientation.signs 20 0xb1a991b7b1a5ba957195a975a9b1a7b1b5a1ba5191b797b5a1b5b195b5a1b1a991b7b1a5b195ba75) = box30312_3_gram2_run0 :=
  box30312_3_gram2_run0_eq

def box30312_3_gram2 : Tree 12 := .close 20 0xb1a991b7b1a5ba957195a975a9b1a7b1b5a1ba5191b797b5a1b5b195b5a1b1a991b7b1a5b195ba75
private theorem box30312_3_gram2_checked : box30312_3_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram2_run (by decide +kernel)

private theorem box30312_3_gram3_run : box30312_3_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram1_right

private def box30312_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram1_right 0 0 1 6 (-37891682904820) false).map Grid.toRows)
private def box30312_3_gram3_left : Option (Grid 12) := box30312_3_gram3_leftRows.map Grid.ofRows
private theorem box30312_3_gram3_left_eq : splitChild? row30312Orientation.signs box30312_3_gram1_right 0 0 1 6 (-37891682904820) false = box30312_3_gram3_left := by decide +kernel

private def box30312_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram1_right 0 0 1 6 (-37891682904820) true).map Grid.toRows)
private def box30312_3_gram3_right : Option (Grid 12) := box30312_3_gram3_rightRows.map Grid.ofRows
private theorem box30312_3_gram3_right_eq : splitChild? row30312Orientation.signs box30312_3_gram1_right 0 0 1 6 (-37891682904820) true = box30312_3_gram3_right := by decide +kernel

private def box30312_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651))).map Grid.toRows)
private def box30312_3_gram4_run0 : Option (Grid 12) := box30312_3_gram4_run0Rows.map Grid.ofRows
private theorem box30312_3_gram4_run0_eq : (box30312_3_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651)) = box30312_3_gram4_run0 := by decide +kernel

private theorem box30312_3_gram4_run : box30312_3_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651) = box30312_3_gram4_run0 :=
  box30312_3_gram4_run0_eq

private def box30312_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram4_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box30312_3_gram4_left : Option (Grid 12) := box30312_3_gram4_leftRows.map Grid.ofRows
private theorem box30312_3_gram4_left_eq : splitChild? row30312Orientation.signs box30312_3_gram4_run0 0 0 5 11 (-63937605559043) false = box30312_3_gram4_left := by decide +kernel

private def box30312_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram4_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box30312_3_gram4_right : Option (Grid 12) := box30312_3_gram4_rightRows.map Grid.ofRows
private theorem box30312_3_gram4_right_eq : splitChild? row30312Orientation.signs box30312_3_gram4_run0 0 0 5 11 (-63937605559043) true = box30312_3_gram4_right := by decide +kernel

private def box30312_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_3_gram5_run0 : Option (Grid 12) := box30312_3_gram5_run0Rows.map Grid.ofRows
private theorem box30312_3_gram5_run0_eq : (box30312_3_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_3_gram5_run0 := by decide +kernel

private theorem box30312_3_gram5_run : box30312_3_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_3_gram5_run0 :=
  box30312_3_gram5_run0_eq

private def box30312_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram5_run0 0 0 1 6 (-77164337580504) false).map Grid.toRows)
private def box30312_3_gram5_left : Option (Grid 12) := box30312_3_gram5_leftRows.map Grid.ofRows
private theorem box30312_3_gram5_left_eq : splitChild? row30312Orientation.signs box30312_3_gram5_run0 0 0 1 6 (-77164337580504) false = box30312_3_gram5_left := by decide +kernel

private def box30312_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram5_run0 0 0 1 6 (-77164337580504) true).map Grid.toRows)
private def box30312_3_gram5_right : Option (Grid 12) := box30312_3_gram5_rightRows.map Grid.ofRows
private theorem box30312_3_gram5_right_eq : splitChild? row30312Orientation.signs box30312_3_gram5_run0 0 0 1 6 (-77164337580504) true = box30312_3_gram5_right := by decide +kernel

private def box30312_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram5_left.bind (run row30312Orientation.signs 7 0x21b6b2a6a265ba626571b261a261))).map Grid.toRows)
private def box30312_3_gram6_run0 : Option (Grid 12) := box30312_3_gram6_run0Rows.map Grid.ofRows
private theorem box30312_3_gram6_run0_eq : (box30312_3_gram5_left.bind (run row30312Orientation.signs 7 0x21b6b2a6a265ba626571b261a261)) = box30312_3_gram6_run0 := by decide +kernel

private theorem box30312_3_gram6_run : box30312_3_gram5_left.bind (run row30312Orientation.signs 7 0x21b6b2a6a265ba626571b261a261) = box30312_3_gram6_run0 :=
  box30312_3_gram6_run0_eq

def box30312_3_gram6 : Tree 12 := .close 7 0x21b6b2a6a265ba626571b261a261
private theorem box30312_3_gram6_checked : box30312_3_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram6_run (by decide +kernel)

private theorem box30312_3_gram7_run : box30312_3_gram5_right.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram5_right :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram5_right

private def box30312_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram5_right 0 0 5 6 (52506303443014) false).map Grid.toRows)
private def box30312_3_gram7_left : Option (Grid 12) := box30312_3_gram7_leftRows.map Grid.ofRows
private theorem box30312_3_gram7_left_eq : splitChild? row30312Orientation.signs box30312_3_gram5_right 0 0 5 6 (52506303443014) false = box30312_3_gram7_left := by decide +kernel

private def box30312_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram5_right 0 0 5 6 (52506303443014) true).map Grid.toRows)
private def box30312_3_gram7_right : Option (Grid 12) := box30312_3_gram7_rightRows.map Grid.ofRows
private theorem box30312_3_gram7_right_eq : splitChild? row30312Orientation.signs box30312_3_gram5_right 0 0 5 6 (52506303443014) true = box30312_3_gram7_right := by decide +kernel

private def box30312_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_3_gram8_run0 : Option (Grid 12) := box30312_3_gram8_run0Rows.map Grid.ofRows
private theorem box30312_3_gram8_run0_eq : (box30312_3_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_3_gram8_run0 := by decide +kernel

private theorem box30312_3_gram8_run : box30312_3_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_3_gram8_run0 :=
  box30312_3_gram8_run0_eq

def box30312_3_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_3_gram8_checked : box30312_3_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram8_run (by decide +kernel)

private def box30312_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram7_right.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471ba6174b9a498b4a6b195649165716471b561975196ba74b9b4a964a9b195a9759175b165716598a4a7b196a1a4916571ba61b5619751765191756175b1657165))).map Grid.toRows)
private def box30312_3_gram9_run0 : Option (Grid 12) := box30312_3_gram9_run0Rows.map Grid.ofRows
private theorem box30312_3_gram9_run0_eq : (box30312_3_gram7_right.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471ba6174b9a498b4a6b195649165716471b561975196ba74b9b4a964a9b195a9759175b165716598a4a7b196a1a4916571ba61b5619751765191756175b1657165)) = box30312_3_gram9_run0 := by decide +kernel

private def box30312_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram9_run0.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471))).map Grid.toRows)
private def box30312_3_gram9_run32 : Option (Grid 12) := box30312_3_gram9_run32Rows.map Grid.ofRows
private theorem box30312_3_gram9_run32_eq : (box30312_3_gram9_run0.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471)) = box30312_3_gram9_run32 := by decide +kernel

private def box30312_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram9_run32.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b561))).map Grid.toRows)
private def box30312_3_gram9_run64 : Option (Grid 12) := box30312_3_gram9_run64Rows.map Grid.ofRows
private theorem box30312_3_gram9_run64_eq : (box30312_3_gram9_run32.bind (run row30312Orientation.signs 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b561)) = box30312_3_gram9_run64 := by decide +kernel

private theorem box30312_3_gram9_run : box30312_3_gram7_right.bind (run row30312Orientation.signs 96 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471ba6174b9a498b4a6b195649165716471b561975196ba74b9b4a964a9b195a9759175b165716598a4a7b196a1a4916571ba61b5619751765191756175b1657165) = box30312_3_gram9_run64 :=
  run_from_eq row30312Orientation.signs 32 64 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471ba6174b9a498b4a6b195649165716471b561975196ba74b9b4a964a9b195a9759175b165716598a4a7b196a1a4916571ba61b5619751765191756175b1657165 box30312_3_gram9_run0_eq (run_from_eq row30312Orientation.signs 32 32 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471 box30312_3_gram9_run32_eq (box30312_3_gram9_run64_eq))

def box30312_3_gram9 : Tree 12 := .close 96 0x9461964196baa9756194916496a16471ba6196ba74b9b4a66194a7b176b196a16471ba619761765196ba74b9a498b4a6b19598a4619496a1a4716471ba61b56174619751765196ba74b9b4a6b16571656194a7b196a16571647174b9b4a6b195a9756471ba61b561975196ba74b9a498b4a69175b165716598a4a7b1a4916471ba6174b9a498b4a6b195649165716471b561975196ba74b9b4a964a9b195a9759175b165716598a4a7b196a1a4916571ba61b5619751765191756175b1657165
private theorem box30312_3_gram9_checked : box30312_3_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram9_run (by decide +kernel)

def box30312_3_gram7 : Tree 12 := .split 0 0x0 5 6 (52506303443014) box30312_3_gram8 box30312_3_gram9
private theorem box30312_3_gram7_checked : box30312_3_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram7_run box30312_3_gram7_left_eq box30312_3_gram7_right_eq box30312_3_gram8_checked box30312_3_gram9_checked

def box30312_3_gram5 : Tree 12 := .split 1 0xb195 1 6 (-77164337580504) box30312_3_gram6 box30312_3_gram7
private theorem box30312_3_gram5_checked : box30312_3_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram5_run box30312_3_gram5_left_eq box30312_3_gram5_right_eq box30312_3_gram6_checked box30312_3_gram7_checked

private def box30312_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram4_right.bind (run row30312Orientation.signs 20 0x21bab27676b5a2b565b1a2b176a1b2a1ba21b59797b5a1b2b1a2ba62b162b597b29721b697b5b175))).map Grid.toRows)
private def box30312_3_gram10_run0 : Option (Grid 12) := box30312_3_gram10_run0Rows.map Grid.ofRows
private theorem box30312_3_gram10_run0_eq : (box30312_3_gram4_right.bind (run row30312Orientation.signs 20 0x21bab27676b5a2b565b1a2b176a1b2a1ba21b59797b5a1b2b1a2ba62b162b597b29721b697b5b175)) = box30312_3_gram10_run0 := by decide +kernel

private theorem box30312_3_gram10_run : box30312_3_gram4_right.bind (run row30312Orientation.signs 20 0x21bab27676b5a2b565b1a2b176a1b2a1ba21b59797b5a1b2b1a2ba62b162b597b29721b697b5b175) = box30312_3_gram10_run0 :=
  box30312_3_gram10_run0_eq

def box30312_3_gram10 : Tree 12 := .close 20 0x21bab27676b5a2b565b1a2b176a1b2a1ba21b59797b5a1b2b1a2ba62b162b597b29721b697b5b175
private theorem box30312_3_gram10_checked : box30312_3_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram10_run (by decide +kernel)

def box30312_3_gram4 : Tree 12 := .split 4 0xb276a26565717651 5 11 (-63937605559043) box30312_3_gram5 box30312_3_gram10
private theorem box30312_3_gram4_checked : box30312_3_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram4_run box30312_3_gram4_left_eq box30312_3_gram4_right_eq box30312_3_gram5_checked box30312_3_gram10_checked

private theorem box30312_3_gram11_run : box30312_3_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram3_right

private def box30312_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram3_right 0 0 5 6 (78817259376814) false).map Grid.toRows)
private def box30312_3_gram11_left : Option (Grid 12) := box30312_3_gram11_leftRows.map Grid.ofRows
private theorem box30312_3_gram11_left_eq : splitChild? row30312Orientation.signs box30312_3_gram3_right 0 0 5 6 (78817259376814) false = box30312_3_gram11_left := by decide +kernel

private def box30312_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram3_right 0 0 5 6 (78817259376814) true).map Grid.toRows)
private def box30312_3_gram11_right : Option (Grid 12) := box30312_3_gram11_rightRows.map Grid.ofRows
private theorem box30312_3_gram11_right_eq : splitChild? row30312Orientation.signs box30312_3_gram3_right 0 0 5 6 (78817259376814) true = box30312_3_gram11_right := by decide +kernel

private theorem box30312_3_gram12_run : box30312_3_gram11_left.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram11_left :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram11_left

private def box30312_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram11_left 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box30312_3_gram12_left : Option (Grid 12) := box30312_3_gram12_leftRows.map Grid.ofRows
private theorem box30312_3_gram12_left_eq : splitChild? row30312Orientation.signs box30312_3_gram11_left 0 0 5 11 (-63937605559043) false = box30312_3_gram12_left := by decide +kernel

private def box30312_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram11_left 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box30312_3_gram12_right : Option (Grid 12) := box30312_3_gram12_rightRows.map Grid.ofRows
private theorem box30312_3_gram12_right_eq : splitChild? row30312Orientation.signs box30312_3_gram11_left 0 0 5 11 (-63937605559043) true = box30312_3_gram12_right := by decide +kernel

private def box30312_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_3_gram13_run0 : Option (Grid 12) := box30312_3_gram13_run0Rows.map Grid.ofRows
private theorem box30312_3_gram13_run0_eq : (box30312_3_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_3_gram13_run0 := by decide +kernel

private theorem box30312_3_gram13_run : box30312_3_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_3_gram13_run0 :=
  box30312_3_gram13_run0_eq

private def box30312_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram13_run0 0 0 1 6 (1380971770864) false).map Grid.toRows)
private def box30312_3_gram13_left : Option (Grid 12) := box30312_3_gram13_leftRows.map Grid.ofRows
private theorem box30312_3_gram13_left_eq : splitChild? row30312Orientation.signs box30312_3_gram13_run0 0 0 1 6 (1380971770864) false = box30312_3_gram13_left := by decide +kernel

private def box30312_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram13_run0 0 0 1 6 (1380971770864) true).map Grid.toRows)
private def box30312_3_gram13_right : Option (Grid 12) := box30312_3_gram13_rightRows.map Grid.ofRows
private theorem box30312_3_gram13_right_eq : splitChild? row30312Orientation.signs box30312_3_gram13_run0 0 0 1 6 (1380971770864) true = box30312_3_gram13_right := by decide +kernel

private theorem box30312_3_gram14_run : box30312_3_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_3_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_3_gram13_left

private def box30312_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram13_left 0 0 5 6 (48498894317065) false).map Grid.toRows)
private def box30312_3_gram14_left : Option (Grid 12) := box30312_3_gram14_leftRows.map Grid.ofRows
private theorem box30312_3_gram14_left_eq : splitChild? row30312Orientation.signs box30312_3_gram13_left 0 0 5 6 (48498894317065) false = box30312_3_gram14_left := by decide +kernel

private def box30312_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram13_left 0 0 5 6 (48498894317065) true).map Grid.toRows)
private def box30312_3_gram14_right : Option (Grid 12) := box30312_3_gram14_rightRows.map Grid.ofRows
private theorem box30312_3_gram14_right_eq : splitChild? row30312Orientation.signs box30312_3_gram13_left 0 0 5 6 (48498894317065) true = box30312_3_gram14_right := by decide +kernel

private def box30312_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram14_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_3_gram15_run0 : Option (Grid 12) := box30312_3_gram15_run0Rows.map Grid.ofRows
private theorem box30312_3_gram15_run0_eq : (box30312_3_gram14_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_3_gram15_run0 := by decide +kernel

private theorem box30312_3_gram15_run : box30312_3_gram14_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_3_gram15_run0 :=
  box30312_3_gram15_run0_eq

def box30312_3_gram15 : Tree 12 := .close 1 0xa652
private theorem box30312_3_gram15_checked : box30312_3_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram15_run (by decide +kernel)

private def box30312_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram14_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165))).map Grid.toRows)
private def box30312_3_gram16_run0 : Option (Grid 12) := box30312_3_gram16_run0Rows.map Grid.ofRows
private theorem box30312_3_gram16_run0_eq : (box30312_3_gram14_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165)) = box30312_3_gram16_run0 := by decide +kernel

private theorem box30312_3_gram16_run : box30312_3_gram14_right.bind (run row30312Orientation.signs 6 0xb372b2a9ba61a265b1657165) = box30312_3_gram16_run0 :=
  box30312_3_gram16_run0_eq

private def box30312_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram16_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box30312_3_gram16_left : Option (Grid 12) := box30312_3_gram16_leftRows.map Grid.ofRows
private theorem box30312_3_gram16_left_eq : splitChild? row30312Orientation.signs box30312_3_gram16_run0 0 0 5 11 (-87492275760244) false = box30312_3_gram16_left := by decide +kernel

private def box30312_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram16_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box30312_3_gram16_right : Option (Grid 12) := box30312_3_gram16_rightRows.map Grid.ofRows
private theorem box30312_3_gram16_right_eq : splitChild? row30312Orientation.signs box30312_3_gram16_run0 0 0 5 11 (-87492275760244) true = box30312_3_gram16_right := by decide +kernel

private def box30312_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b721a57195a975ba619651a7b597b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_3_gram17_run0 : Option (Grid 12) := box30312_3_gram17_run0Rows.map Grid.ofRows
private theorem box30312_3_gram17_run0_eq : (box30312_3_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b721a57195a975ba619651a7b597b5a1b591b5b195b165)) = box30312_3_gram17_run0 := by decide +kernel

private theorem box30312_3_gram17_run : box30312_3_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b721a57195a975ba619651a7b597b5a1b591b5b195b165) = box30312_3_gram17_run0 :=
  box30312_3_gram17_run0_eq

def box30312_3_gram17 : Tree 12 := .close 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b721a57195a975ba619651a7b597b5a1b591b5b195b165
private theorem box30312_3_gram17_checked : box30312_3_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram17_run (by decide +kernel)

private def box30312_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram16_right.bind (run row30312Orientation.signs 7 0x327082a686a964a996a197b5b195))).map Grid.toRows)
private def box30312_3_gram18_run0 : Option (Grid 12) := box30312_3_gram18_run0Rows.map Grid.ofRows
private theorem box30312_3_gram18_run0_eq : (box30312_3_gram16_right.bind (run row30312Orientation.signs 7 0x327082a686a964a996a197b5b195)) = box30312_3_gram18_run0 := by decide +kernel

private theorem box30312_3_gram18_run : box30312_3_gram16_right.bind (run row30312Orientation.signs 7 0x327082a686a964a996a197b5b195) = box30312_3_gram18_run0 :=
  box30312_3_gram18_run0_eq

private def box30312_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram18_run0 0 0 1 6 (-18255355566978) false).map Grid.toRows)
private def box30312_3_gram18_left : Option (Grid 12) := box30312_3_gram18_leftRows.map Grid.ofRows
private theorem box30312_3_gram18_left_eq : splitChild? row30312Orientation.signs box30312_3_gram18_run0 0 0 1 6 (-18255355566978) false = box30312_3_gram18_left := by decide +kernel

private def box30312_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram18_run0 0 0 1 6 (-18255355566978) true).map Grid.toRows)
private def box30312_3_gram18_right : Option (Grid 12) := box30312_3_gram18_rightRows.map Grid.ofRows
private theorem box30312_3_gram18_right_eq : splitChild? row30312Orientation.signs box30312_3_gram18_run0 0 0 1 6 (-18255355566978) true = box30312_3_gram18_right := by decide +kernel

private def box30312_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a58194ba619175b1657165))).map Grid.toRows)
private def box30312_3_gram19_run0 : Option (Grid 12) := box30312_3_gram19_run0Rows.map Grid.ofRows
private theorem box30312_3_gram19_run0_eq : (box30312_3_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a58194ba619175b1657165)) = box30312_3_gram19_run0 := by decide +kernel

private theorem box30312_3_gram19_run : box30312_3_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a58194ba619175b1657165) = box30312_3_gram19_run0 :=
  box30312_3_gram19_run0_eq

private def box30312_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram19_run0 0 0 5 6 (63658076846939) false).map Grid.toRows)
private def box30312_3_gram19_left : Option (Grid 12) := box30312_3_gram19_leftRows.map Grid.ofRows
private theorem box30312_3_gram19_left_eq : splitChild? row30312Orientation.signs box30312_3_gram19_run0 0 0 5 6 (63658076846939) false = box30312_3_gram19_left := by decide +kernel

private def box30312_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram19_run0 0 0 5 6 (63658076846939) true).map Grid.toRows)
private def box30312_3_gram19_right : Option (Grid 12) := box30312_3_gram19_rightRows.map Grid.ofRows
private theorem box30312_3_gram19_right_eq : splitChild? row30312Orientation.signs box30312_3_gram19_run0 0 0 5 6 (63658076846939) true = box30312_3_gram19_right := by decide +kernel

private def box30312_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_3_gram20_run0 : Option (Grid 12) := box30312_3_gram20_run0Rows.map Grid.ofRows
private theorem box30312_3_gram20_run0_eq : (box30312_3_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_3_gram20_run0 := by decide +kernel

private theorem box30312_3_gram20_run : box30312_3_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_3_gram20_run0 :=
  box30312_3_gram20_run0_eq

def box30312_3_gram20 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_3_gram20_checked : box30312_3_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram20_run (by decide +kernel)

private def box30312_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram19_right.bind (run row30312Orientation.signs 32 0x4293428343924382937242718231321042ba81ba74b9b4a982a943a8a49821b6b2a63176a392637276b1b4a1a4914271ba6198413120321081bab8a931b7a2b672a5a9759175ba65a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_3_gram21_run0 : Option (Grid 12) := box30312_3_gram21_run0Rows.map Grid.ofRows
private theorem box30312_3_gram21_run0_eq : (box30312_3_gram19_right.bind (run row30312Orientation.signs 32 0x4293428343924382937242718231321042ba81ba74b9b4a982a943a8a49821b6b2a63176a392637276b1b4a1a4914271ba6198413120321081bab8a931b7a2b672a5a9759175ba65a765b265a265b165a16571652165)) = box30312_3_gram21_run0 := by decide +kernel

private def box30312_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram21_run0.bind (run row30312Orientation.signs 11 0x4293428343924382937242718231321042ba81ba74b9))).map Grid.toRows)
private def box30312_3_gram21_run32 : Option (Grid 12) := box30312_3_gram21_run32Rows.map Grid.ofRows
private theorem box30312_3_gram21_run32_eq : (box30312_3_gram21_run0.bind (run row30312Orientation.signs 11 0x4293428343924382937242718231321042ba81ba74b9)) = box30312_3_gram21_run32 := by decide +kernel

private theorem box30312_3_gram21_run : box30312_3_gram19_right.bind (run row30312Orientation.signs 43 0x4293428343924382937242718231321042ba81ba74b9b4a982a943a8a49821b6b2a63176a392637276b1b4a1a4914271ba6198413120321081bab8a931b7a2b672a5a9759175ba65a765b265a265b165a16571652165) = box30312_3_gram21_run32 :=
  run_from_eq row30312Orientation.signs 32 11 0x4293428343924382937242718231321042ba81ba74b9b4a982a943a8a49821b6b2a63176a392637276b1b4a1a4914271ba6198413120321081bab8a931b7a2b672a5a9759175ba65a765b265a265b165a16571652165 box30312_3_gram21_run0_eq (box30312_3_gram21_run32_eq)

def box30312_3_gram21 : Tree 12 := .close 43 0x4293428343924382937242718231321042ba81ba74b9b4a982a943a8a49821b6b2a63176a392637276b1b4a1a4914271ba6198413120321081bab8a931b7a2b672a5a9759175ba65a765b265a265b165a16571652165
private theorem box30312_3_gram21_checked : box30312_3_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram21_run (by decide +kernel)

def box30312_3_gram19 : Tree 12 := .split 9 0xb37293b7b265b2a58194ba619175b1657165 5 6 (63658076846939) box30312_3_gram20 box30312_3_gram21
private theorem box30312_3_gram19_checked : box30312_3_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram19_run box30312_3_gram19_left_eq box30312_3_gram19_right_eq box30312_3_gram20_checked box30312_3_gram21_checked

private def box30312_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram18_right.bind (run row30312Orientation.signs 32 0x43a87492a39293723172427132107492317242713210749231724271321042a63176749263726471321093b742a69176317674926372647142714251312096ba74b9b4a921a672a5a97576b1ba61a761))).map Grid.toRows)
private def box30312_3_gram22_run0 : Option (Grid 12) := box30312_3_gram22_run0Rows.map Grid.ofRows
private theorem box30312_3_gram22_run0_eq : (box30312_3_gram18_right.bind (run row30312Orientation.signs 32 0x43a87492a39293723172427132107492317242713210749231724271321042a63176749263726471321093b742a69176317674926372647142714251312096ba74b9b4a921a672a5a97576b1ba61a761)) = box30312_3_gram22_run0 := by decide +kernel

private def box30312_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram22_run0.bind (run row30312Orientation.signs 8 0x43a87492a39293723172427132107492))).map Grid.toRows)
private def box30312_3_gram22_run32 : Option (Grid 12) := box30312_3_gram22_run32Rows.map Grid.ofRows
private theorem box30312_3_gram22_run32_eq : (box30312_3_gram22_run0.bind (run row30312Orientation.signs 8 0x43a87492a39293723172427132107492)) = box30312_3_gram22_run32 := by decide +kernel

private theorem box30312_3_gram22_run : box30312_3_gram18_right.bind (run row30312Orientation.signs 40 0x43a87492a39293723172427132107492317242713210749231724271321042a63176749263726471321093b742a69176317674926372647142714251312096ba74b9b4a921a672a5a97576b1ba61a761) = box30312_3_gram22_run32 :=
  run_from_eq row30312Orientation.signs 32 8 0x43a87492a39293723172427132107492317242713210749231724271321042a63176749263726471321093b742a69176317674926372647142714251312096ba74b9b4a921a672a5a97576b1ba61a761 box30312_3_gram22_run0_eq (box30312_3_gram22_run32_eq)

private def box30312_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram22_run32 0 0 5 6 (63658076846939) false).map Grid.toRows)
private def box30312_3_gram22_left : Option (Grid 12) := box30312_3_gram22_leftRows.map Grid.ofRows
private theorem box30312_3_gram22_left_eq : splitChild? row30312Orientation.signs box30312_3_gram22_run32 0 0 5 6 (63658076846939) false = box30312_3_gram22_left := by decide +kernel

private def box30312_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram22_run32 0 0 5 6 (63658076846939) true).map Grid.toRows)
private def box30312_3_gram22_right : Option (Grid 12) := box30312_3_gram22_rightRows.map Grid.ofRows
private theorem box30312_3_gram22_right_eq : splitChild? row30312Orientation.signs box30312_3_gram22_run32 0 0 5 6 (63658076846939) true = box30312_3_gram22_right := by decide +kernel

private def box30312_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_3_gram23_run0 : Option (Grid 12) := box30312_3_gram23_run0Rows.map Grid.ofRows
private theorem box30312_3_gram23_run0_eq : (box30312_3_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_3_gram23_run0 := by decide +kernel

private theorem box30312_3_gram23_run : box30312_3_gram22_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_3_gram23_run0 :=
  box30312_3_gram23_run0_eq

def box30312_3_gram23 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_3_gram23_checked : box30312_3_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram23_run (by decide +kernel)

private def box30312_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram22_right.bind (run row30312Orientation.signs 32 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a39293726372743276b14271ba61936186313120321096ba81bab8a943a8a2b692b6b2a696b572a5a975a765b265a265b165716521658194a39263723172743242713210))).map Grid.toRows)
private def box30312_3_gram24_run0 : Option (Grid 12) := box30312_3_gram24_run0Rows.map Grid.ofRows
private theorem box30312_3_gram24_run0_eq : (box30312_3_gram22_right.bind (run row30312Orientation.signs 32 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a39293726372743276b14271ba61936186313120321096ba81bab8a943a8a2b692b6b2a696b572a5a975a765b265a265b165716521658194a39263723172743242713210)) = box30312_3_gram24_run0 := by decide +kernel

private def box30312_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram24_run0.bind (run row30312Orientation.signs 17 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a3929372))).map Grid.toRows)
private def box30312_3_gram24_run32 : Option (Grid 12) := box30312_3_gram24_run32Rows.map Grid.ofRows
private theorem box30312_3_gram24_run32_eq : (box30312_3_gram24_run0.bind (run row30312Orientation.signs 17 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a3929372)) = box30312_3_gram24_run32 := by decide +kernel

private theorem box30312_3_gram24_run : box30312_3_gram22_right.bind (run row30312Orientation.signs 49 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a39293726372743276b14271ba61936186313120321096ba81bab8a943a8a2b692b6b2a696b572a5a975a765b265a265b165716521658194a39263723172743242713210) = box30312_3_gram24_run32 :=
  run_from_eq row30312Orientation.signs 32 17 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a39293726372743276b14271ba61936186313120321096ba81bab8a943a8a2b692b6b2a696b572a5a975a765b265a265b165716521658194a39263723172743242713210 box30312_3_gram24_run0_eq (box30312_3_gram24_run32_eq)

def box30312_3_gram24 : Tree 12 := .close 49 0x4293428382434392937293424271321043a892b6b2a682a6317672a5a492a39293726372743276b14271ba61936186313120321096ba81bab8a943a8a2b692b6b2a696b572a5a975a765b265a265b165716521658194a39263723172743242713210
private theorem box30312_3_gram24_checked : box30312_3_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram24_run (by decide +kernel)

def box30312_3_gram22 : Tree 12 := .split 40 0x43a87492a39293723172427132107492317242713210749231724271321042a63176749263726471321093b742a69176317674926372647142714251312096ba74b9b4a921a672a5a97576b1ba61a761 5 6 (63658076846939) box30312_3_gram23 box30312_3_gram24
private theorem box30312_3_gram22_checked : box30312_3_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram22_run box30312_3_gram22_left_eq box30312_3_gram22_right_eq box30312_3_gram23_checked box30312_3_gram24_checked

def box30312_3_gram18 : Tree 12 := .split 7 0x327082a686a964a996a197b5b195 1 6 (-18255355566978) box30312_3_gram19 box30312_3_gram22
private theorem box30312_3_gram18_checked : box30312_3_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram18_run box30312_3_gram18_left_eq box30312_3_gram18_right_eq box30312_3_gram19_checked box30312_3_gram22_checked

def box30312_3_gram16 : Tree 12 := .split 6 0xb372b2a9ba61a265b1657165 5 11 (-87492275760244) box30312_3_gram17 box30312_3_gram18
private theorem box30312_3_gram16_checked : box30312_3_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram16_run box30312_3_gram16_left_eq box30312_3_gram16_right_eq box30312_3_gram17_checked box30312_3_gram18_checked

def box30312_3_gram14 : Tree 12 := .split 0 0x0 5 6 (48498894317065) box30312_3_gram15 box30312_3_gram16
private theorem box30312_3_gram14_checked : box30312_3_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram14_run box30312_3_gram14_left_eq box30312_3_gram14_right_eq box30312_3_gram15_checked box30312_3_gram16_checked

private def box30312_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram13_right.bind (run row30312Orientation.signs 9 0x3270b37270323270702121a672a5a265a761))).map Grid.toRows)
private def box30312_3_gram25_run0 : Option (Grid 12) := box30312_3_gram25_run0Rows.map Grid.ofRows
private theorem box30312_3_gram25_run0_eq : (box30312_3_gram13_right.bind (run row30312Orientation.signs 9 0x3270b37270323270702121a672a5a265a761)) = box30312_3_gram25_run0 := by decide +kernel

private theorem box30312_3_gram25_run : box30312_3_gram13_right.bind (run row30312Orientation.signs 9 0x3270b37270323270702121a672a5a265a761) = box30312_3_gram25_run0 :=
  box30312_3_gram25_run0_eq

private def box30312_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram25_run0 0 0 5 11 (-87492275760244) false).map Grid.toRows)
private def box30312_3_gram25_left : Option (Grid 12) := box30312_3_gram25_leftRows.map Grid.ofRows
private theorem box30312_3_gram25_left_eq : splitChild? row30312Orientation.signs box30312_3_gram25_run0 0 0 5 11 (-87492275760244) false = box30312_3_gram25_left := by decide +kernel

private def box30312_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram25_run0 0 0 5 11 (-87492275760244) true).map Grid.toRows)
private def box30312_3_gram25_right : Option (Grid 12) := box30312_3_gram25_rightRows.map Grid.ofRows
private theorem box30312_3_gram25_right_eq : splitChild? row30312Orientation.signs box30312_3_gram25_run0 0 0 5 11 (-87492275760244) true = box30312_3_gram25_right := by decide +kernel

private def box30312_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram25_left.bind (run row30312Orientation.signs 32 0x934242313120321042bab4a943a8a498b2763176a97598a4a39243929372637276b1a4b14271a76131203210b4a9a4983176749542957195a97598a47492637276b1a49154914271ba61312093b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_3_gram26_run0 : Option (Grid 12) := box30312_3_gram26_run0Rows.map Grid.ofRows
private theorem box30312_3_gram26_run0_eq : (box30312_3_gram25_left.bind (run row30312Orientation.signs 32 0x934242313120321042bab4a943a8a498b2763176a97598a4a39243929372637276b1a4b14271a76131203210b4a9a4983176749542957195a97598a47492637276b1a49154914271ba61312093b721a697b5a1b591b5b1a5b195)) = box30312_3_gram26_run0 := by decide +kernel

private def box30312_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram26_run0.bind (run row30312Orientation.signs 13 0x934242313120321042bab4a943a8a498b2763176a97598a4a392))).map Grid.toRows)
private def box30312_3_gram26_run32 : Option (Grid 12) := box30312_3_gram26_run32Rows.map Grid.ofRows
private theorem box30312_3_gram26_run32_eq : (box30312_3_gram26_run0.bind (run row30312Orientation.signs 13 0x934242313120321042bab4a943a8a498b2763176a97598a4a392)) = box30312_3_gram26_run32 := by decide +kernel

private theorem box30312_3_gram26_run : box30312_3_gram25_left.bind (run row30312Orientation.signs 45 0x934242313120321042bab4a943a8a498b2763176a97598a4a39243929372637276b1a4b14271a76131203210b4a9a4983176749542957195a97598a47492637276b1a49154914271ba61312093b721a697b5a1b591b5b1a5b195) = box30312_3_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 13 0x934242313120321042bab4a943a8a498b2763176a97598a4a39243929372637276b1a4b14271a76131203210b4a9a4983176749542957195a97598a47492637276b1a49154914271ba61312093b721a697b5a1b591b5b1a5b195 box30312_3_gram26_run0_eq (box30312_3_gram26_run32_eq)

def box30312_3_gram26 : Tree 12 := .close 45 0x934242313120321042bab4a943a8a498b2763176a97598a4a39243929372637276b1a4b14271a76131203210b4a9a4983176749542957195a97598a47492637276b1a49154914271ba61312093b721a697b5a1b591b5b1a5b195
private theorem box30312_3_gram26_checked : box30312_3_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram26_run (by decide +kernel)

private def box30312_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram25_right.bind (run row30312Orientation.signs 8 0xb2a9749276b14271ba6174b997b5b165))).map Grid.toRows)
private def box30312_3_gram27_run0 : Option (Grid 12) := box30312_3_gram27_run0Rows.map Grid.ofRows
private theorem box30312_3_gram27_run0_eq : (box30312_3_gram25_right.bind (run row30312Orientation.signs 8 0xb2a9749276b14271ba6174b997b5b165)) = box30312_3_gram27_run0 := by decide +kernel

private theorem box30312_3_gram27_run : box30312_3_gram25_right.bind (run row30312Orientation.signs 8 0xb2a9749276b14271ba6174b997b5b165) = box30312_3_gram27_run0 :=
  box30312_3_gram27_run0_eq

private def box30312_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram27_run0 0 0 5 6 (57059054429322) false).map Grid.toRows)
private def box30312_3_gram27_left : Option (Grid 12) := box30312_3_gram27_leftRows.map Grid.ofRows
private theorem box30312_3_gram27_left_eq : splitChild? row30312Orientation.signs box30312_3_gram27_run0 0 0 5 6 (57059054429322) false = box30312_3_gram27_left := by decide +kernel

private def box30312_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram27_run0 0 0 5 6 (57059054429322) true).map Grid.toRows)
private def box30312_3_gram27_right : Option (Grid 12) := box30312_3_gram27_rightRows.map Grid.ofRows
private theorem box30312_3_gram27_right_eq : splitChild? row30312Orientation.signs box30312_3_gram27_run0 0 0 5 6 (57059054429322) true = box30312_3_gram27_right := by decide +kernel

private def box30312_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram27_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_3_gram28_run0 : Option (Grid 12) := box30312_3_gram28_run0Rows.map Grid.ofRows
private theorem box30312_3_gram28_run0_eq : (box30312_3_gram27_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_3_gram28_run0 := by decide +kernel

private theorem box30312_3_gram28_run : box30312_3_gram27_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_3_gram28_run0 :=
  box30312_3_gram28_run0_eq

def box30312_3_gram28 : Tree 12 := .close 1 0xa265
private theorem box30312_3_gram28_checked : box30312_3_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram28_run (by decide +kernel)

private def box30312_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram27_right.bind (run row30312Orientation.signs 32 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120321092b63176749263724271327096ba93b7b2a672a5a97574924271ba61a7617021312074b9b4a942a996b576b572a5a9759675a765b265a265b16521656152))).map Grid.toRows)
private def box30312_3_gram29_run0 : Option (Grid 12) := box30312_3_gram29_run0Rows.map Grid.ofRows
private theorem box30312_3_gram29_run0_eq : (box30312_3_gram27_right.bind (run row30312Orientation.signs 32 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120321092b63176749263724271327096ba93b7b2a672a5a97574924271ba61a7617021312074b9b4a942a996b576b572a5a9759675a765b265a265b16521656152)) = box30312_3_gram29_run0 := by decide +kernel

private def box30312_3_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram29_run0.bind (run row30312Orientation.signs 32 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120))).map Grid.toRows)
private def box30312_3_gram29_run32 : Option (Grid 12) := box30312_3_gram29_run32Rows.map Grid.ofRows
private theorem box30312_3_gram29_run32_eq : (box30312_3_gram29_run0.bind (run row30312Orientation.signs 32 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120)) = box30312_3_gram29_run32 := by decide +kernel

private def box30312_3_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram29_run32.bind (run row30312Orientation.signs 20 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b43242713210))).map Grid.toRows)
private def box30312_3_gram29_run64 : Option (Grid 12) := box30312_3_gram29_run64Rows.map Grid.ofRows
private theorem box30312_3_gram29_run64_eq : (box30312_3_gram29_run32.bind (run row30312Orientation.signs 20 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b43242713210)) = box30312_3_gram29_run64 := by decide +kernel

private theorem box30312_3_gram29_run : box30312_3_gram27_right.bind (run row30312Orientation.signs 84 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120321092b63176749263724271327096ba93b7b2a672a5a97574924271ba61a7617021312074b9b4a942a996b576b572a5a9759675a765b265a265b16521656152) = box30312_3_gram29_run64 :=
  run_from_eq row30312Orientation.signs 32 52 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120321092b63176749263724271327096ba93b7b2a672a5a97574924271ba61a7617021312074b9b4a942a996b576b572a5a9759675a765b265a265b16521656152 box30312_3_gram29_run0_eq (run_from_eq row30312Orientation.signs 32 20 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120 box30312_3_gram29_run32_eq (box30312_3_gram29_run64_eq))

def box30312_3_gram29 : Tree 12 := .close 84 0x74313120321074b9b4a931a943a8719591a4a384a4839143a492a392439293729342b4324271321043a8a4927492a392b372937231729342743242713120321043a8a3929372317274323120321043a8a492a3929372317242713120321031767492637242713120321092b63176749263724271327096ba93b7b2a672a5a97574924271ba61a7617021312074b9b4a942a996b576b572a5a9759675a765b265a265b16521656152
private theorem box30312_3_gram29_checked : box30312_3_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram29_run (by decide +kernel)

def box30312_3_gram27 : Tree 12 := .split 8 0xb2a9749276b14271ba6174b997b5b165 5 6 (57059054429322) box30312_3_gram28 box30312_3_gram29
private theorem box30312_3_gram27_checked : box30312_3_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram27_run box30312_3_gram27_left_eq box30312_3_gram27_right_eq box30312_3_gram28_checked box30312_3_gram29_checked

def box30312_3_gram25 : Tree 12 := .split 9 0x3270b37270323270702121a672a5a265a761 5 11 (-87492275760244) box30312_3_gram26 box30312_3_gram27
private theorem box30312_3_gram25_checked : box30312_3_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram25_run box30312_3_gram25_left_eq box30312_3_gram25_right_eq box30312_3_gram26_checked box30312_3_gram27_checked

def box30312_3_gram13 : Tree 12 := .split 2 0xb1a5b195 1 6 (1380971770864) box30312_3_gram14 box30312_3_gram25
private theorem box30312_3_gram13_checked : box30312_3_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram13_run box30312_3_gram13_left_eq box30312_3_gram13_right_eq box30312_3_gram14_checked box30312_3_gram25_checked

private def box30312_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram12_right.bind (run row30312Orientation.signs 18 0x97b696b576b5967565b265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5))).map Grid.toRows)
private def box30312_3_gram30_run0 : Option (Grid 12) := box30312_3_gram30_run0Rows.map Grid.ofRows
private theorem box30312_3_gram30_run0_eq : (box30312_3_gram12_right.bind (run row30312Orientation.signs 18 0x97b696b576b5967565b265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5)) = box30312_3_gram30_run0 := by decide +kernel

private theorem box30312_3_gram30_run : box30312_3_gram12_right.bind (run row30312Orientation.signs 18 0x97b696b576b5967565b265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5) = box30312_3_gram30_run0 :=
  box30312_3_gram30_run0_eq

def box30312_3_gram30 : Tree 12 := .close 18 0x97b696b576b5967565b265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5
private theorem box30312_3_gram30_checked : box30312_3_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram30_run (by decide +kernel)

def box30312_3_gram12 : Tree 12 := .split 0 0x0 5 11 (-63937605559043) box30312_3_gram13 box30312_3_gram30
private theorem box30312_3_gram12_checked : box30312_3_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram12_run box30312_3_gram12_left_eq box30312_3_gram12_right_eq box30312_3_gram13_checked box30312_3_gram30_checked

private def box30312_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram11_right.bind (run row30312Orientation.signs 4 0x3270b27676516175))).map Grid.toRows)
private def box30312_3_gram31_run0 : Option (Grid 12) := box30312_3_gram31_run0Rows.map Grid.ofRows
private theorem box30312_3_gram31_run0_eq : (box30312_3_gram11_right.bind (run row30312Orientation.signs 4 0x3270b27676516175)) = box30312_3_gram31_run0 := by decide +kernel

private theorem box30312_3_gram31_run : box30312_3_gram11_right.bind (run row30312Orientation.signs 4 0x3270b27676516175) = box30312_3_gram31_run0 :=
  box30312_3_gram31_run0_eq

private def box30312_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram31_run0 0 0 5 11 (-63937605559043) false).map Grid.toRows)
private def box30312_3_gram31_left : Option (Grid 12) := box30312_3_gram31_leftRows.map Grid.ofRows
private theorem box30312_3_gram31_left_eq : splitChild? row30312Orientation.signs box30312_3_gram31_run0 0 0 5 11 (-63937605559043) false = box30312_3_gram31_left := by decide +kernel

private def box30312_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram31_run0 0 0 5 11 (-63937605559043) true).map Grid.toRows)
private def box30312_3_gram31_right : Option (Grid 12) := box30312_3_gram31_rightRows.map Grid.ofRows
private theorem box30312_3_gram31_right_eq : splitChild? row30312Orientation.signs box30312_3_gram31_run0 0 0 5 11 (-63937605559043) true = box30312_3_gram31_right := by decide +kernel

private def box30312_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram31_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_3_gram32_run0 : Option (Grid 12) := box30312_3_gram32_run0Rows.map Grid.ofRows
private theorem box30312_3_gram32_run0_eq : (box30312_3_gram31_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_3_gram32_run0 := by decide +kernel

private theorem box30312_3_gram32_run : box30312_3_gram31_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_3_gram32_run0 :=
  box30312_3_gram32_run0_eq

private def box30312_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram32_run0 0 0 1 6 (7111807616092) false).map Grid.toRows)
private def box30312_3_gram32_left : Option (Grid 12) := box30312_3_gram32_leftRows.map Grid.ofRows
private theorem box30312_3_gram32_left_eq : splitChild? row30312Orientation.signs box30312_3_gram32_run0 0 0 1 6 (7111807616092) false = box30312_3_gram32_left := by decide +kernel

private def box30312_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram32_run0 0 0 1 6 (7111807616092) true).map Grid.toRows)
private def box30312_3_gram32_right : Option (Grid 12) := box30312_3_gram32_rightRows.map Grid.ofRows
private theorem box30312_3_gram32_right_eq : splitChild? row30312Orientation.signs box30312_3_gram32_run0 0 0 1 6 (7111807616092) true = box30312_3_gram32_right := by decide +kernel

private def box30312_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram32_left.bind (run row30312Orientation.signs 32 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b1975174513120321064a9b1a993b73176217672a54295a9759175a265b16571657492b372637276b154916571ba61a761327072a59175a265b1657165706260526571a76150617651))).map Grid.toRows)
private def box30312_3_gram33_run0 : Option (Grid 12) := box30312_3_gram33_run0Rows.map Grid.ofRows
private theorem box30312_3_gram33_run0_eq : (box30312_3_gram32_left.bind (run row30312Orientation.signs 32 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b1975174513120321064a9b1a993b73176217672a54295a9759175a265b16571657492b372637276b154916571ba61a761327072a59175a265b1657165706260526571a76150617651)) = box30312_3_gram33_run0 := by decide +kernel

private def box30312_3_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram33_run0.bind (run row30312Orientation.signs 32 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b19751745131203210))).map Grid.toRows)
private def box30312_3_gram33_run32 : Option (Grid 12) := box30312_3_gram33_run32Rows.map Grid.ofRows
private theorem box30312_3_gram33_run32_eq : (box30312_3_gram33_run0.bind (run row30312Orientation.signs 32 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b19751745131203210)) = box30312_3_gram33_run32 := by decide +kernel

private def box30312_3_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram33_run32.bind (run row30312Orientation.signs 18 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba))).map Grid.toRows)
private def box30312_3_gram33_run64 : Option (Grid 12) := box30312_3_gram33_run64Rows.map Grid.ofRows
private theorem box30312_3_gram33_run64_eq : (box30312_3_gram33_run32.bind (run row30312Orientation.signs 18 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba)) = box30312_3_gram33_run64 := by decide +kernel

private theorem box30312_3_gram33_run : box30312_3_gram32_left.bind (run row30312Orientation.signs 82 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b1975174513120321064a9b1a993b73176217672a54295a9759175a265b16571657492b372637276b154916571ba61a761327072a59175a265b1657165706260526571a76150617651) = box30312_3_gram33_run64 :=
  run_from_eq row30312Orientation.signs 32 50 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b1975174513120321064a9b1a993b73176217672a54295a9759175a265b16571657492b372637276b154916571ba61a761327072a59175a265b1657165706260526571a76150617651 box30312_3_gram33_run0_eq (run_from_eq row30312Orientation.signs 32 18 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b19751745131203210 box30312_3_gram33_run32_eq (box30312_3_gram33_run64_eq))

def box30312_3_gram33 : Tree 12 := .close 82 0x81a68694819491849672983276b1647182a6749293729342743242718631321096ba42ba81bab8a9b4a9b2a9b1a943a8a498b2763176217672a598a481947492a392439293726372a4914271ba61a7613120321031762176637276b1975174513120321064a9b1a993b73176217672a54295a9759175a265b16571657492b372637276b154916571ba61a761327072a59175a265b1657165706260526571a76150617651
private theorem box30312_3_gram33_checked : box30312_3_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram33_run (by decide +kernel)

private def box30312_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram32_right.bind (run row30312Orientation.signs 6 0x3270702121a672a56571a761))).map Grid.toRows)
private def box30312_3_gram34_run0 : Option (Grid 12) := box30312_3_gram34_run0Rows.map Grid.ofRows
private theorem box30312_3_gram34_run0_eq : (box30312_3_gram32_right.bind (run row30312Orientation.signs 6 0x3270702121a672a56571a761)) = box30312_3_gram34_run0 := by decide +kernel

private theorem box30312_3_gram34_run : box30312_3_gram32_right.bind (run row30312Orientation.signs 6 0x3270702121a672a56571a761) = box30312_3_gram34_run0 :=
  box30312_3_gram34_run0_eq

private def box30312_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram34_run0 0 0 5 6 (107046363843800) false).map Grid.toRows)
private def box30312_3_gram34_left : Option (Grid 12) := box30312_3_gram34_leftRows.map Grid.ofRows
private theorem box30312_3_gram34_left_eq : splitChild? row30312Orientation.signs box30312_3_gram34_run0 0 0 5 6 (107046363843800) false = box30312_3_gram34_left := by decide +kernel

private def box30312_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_3_gram34_run0 0 0 5 6 (107046363843800) true).map Grid.toRows)
private def box30312_3_gram34_right : Option (Grid 12) := box30312_3_gram34_rightRows.map Grid.ofRows
private theorem box30312_3_gram34_right_eq : splitChild? row30312Orientation.signs box30312_3_gram34_run0 0 0 5 6 (107046363843800) true = box30312_3_gram34_right := by decide +kernel

private def box30312_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram34_left.bind (run row30312Orientation.signs 32 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120321081bab8a96372317276b131203210b1a93172ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152))).map Grid.toRows)
private def box30312_3_gram35_run0 : Option (Grid 12) := box30312_3_gram35_run0Rows.map Grid.ofRows
private theorem box30312_3_gram35_run0_eq : (box30312_3_gram34_left.bind (run row30312Orientation.signs 32 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120321081bab8a96372317276b131203210b1a93172ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152)) = box30312_3_gram35_run0 := by decide +kernel

private def box30312_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram35_run0.bind (run row30312Orientation.signs 17 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120))).map Grid.toRows)
private def box30312_3_gram35_run32 : Option (Grid 12) := box30312_3_gram35_run32Rows.map Grid.ofRows
private theorem box30312_3_gram35_run32_eq : (box30312_3_gram35_run0.bind (run row30312Orientation.signs 17 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120)) = box30312_3_gram35_run32 := by decide +kernel

private theorem box30312_3_gram35_run : box30312_3_gram34_left.bind (run row30312Orientation.signs 49 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120321081bab8a96372317276b131203210b1a93172ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152) = box30312_3_gram35_run32 :=
  run_from_eq row30312Orientation.signs 32 17 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120321081bab8a96372317276b131203210b1a93172ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152 box30312_3_gram35_run0_eq (box30312_3_gram35_run32_eq)

def box30312_3_gram35 : Tree 12 := .close 49 0x61a881a6819491849832936186313120321096ba82a681a693726372317286313120321081bab8a96372317276b131203210b1a93172ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a761312072a59175a265b165716521656152
private theorem box30312_3_gram35_checked : box30312_3_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box30312_3_gram35_run (by decide +kernel)

private def box30312_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram34_right.bind (run row30312Orientation.signs 7 0x7652657172617651617571656152))).map Grid.toRows)
private def box30312_3_gram36_run0 : Option (Grid 12) := box30312_3_gram36_run0Rows.map Grid.ofRows
private theorem box30312_3_gram36_run0_eq : (box30312_3_gram34_right.bind (run row30312Orientation.signs 7 0x7652657172617651617571656152)) = box30312_3_gram36_run0 := by decide +kernel

private theorem box30312_3_gram36_run : box30312_3_gram34_right.bind (run row30312Orientation.signs 7 0x7652657172617651617571656152) = box30312_3_gram36_run0 :=
  box30312_3_gram36_run0_eq

def box30312_3_gram36 : Tree 12 := .close 7 0x7652657172617651617571656152
private theorem box30312_3_gram36_checked : box30312_3_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram36_run (by decide +kernel)

def box30312_3_gram34 : Tree 12 := .split 6 0x3270702121a672a56571a761 5 6 (107046363843800) box30312_3_gram35 box30312_3_gram36
private theorem box30312_3_gram34_checked : box30312_3_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram34_run box30312_3_gram34_left_eq box30312_3_gram34_right_eq box30312_3_gram35_checked box30312_3_gram36_checked

def box30312_3_gram32 : Tree 12 := .split 1 0xb195 1 6 (7111807616092) box30312_3_gram33 box30312_3_gram34
private theorem box30312_3_gram32_checked : box30312_3_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram32_run box30312_3_gram32_left_eq box30312_3_gram32_right_eq box30312_3_gram33_checked box30312_3_gram34_checked

private def box30312_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram31_right.bind (run row30312Orientation.signs 32 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597b297b276a7b597b572b5b1a591a5a9752175703276b1425174b954b986a9b4a9b597b297a7b597b572a5b1a5a9759672ba61b597a7b597b5b1a5b59797b5b175))).map Grid.toRows)
private def box30312_3_gram37_run0 : Option (Grid 12) := box30312_3_gram37_run0Rows.map Grid.ofRows
private theorem box30312_3_gram37_run0_eq : (box30312_3_gram31_right.bind (run row30312Orientation.signs 32 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597b297b276a7b597b572b5b1a591a5a9752175703276b1425174b954b986a9b4a9b597b297a7b597b572a5b1a5a9759672ba61b597a7b597b5b1a5b59797b5b175)) = box30312_3_gram37_run0 := by decide +kernel

private def box30312_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram37_run0.bind (run row30312Orientation.signs 32 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597))).map Grid.toRows)
private def box30312_3_gram37_run32 : Option (Grid 12) := box30312_3_gram37_run32Rows.map Grid.ofRows
private theorem box30312_3_gram37_run32_eq : (box30312_3_gram37_run0.bind (run row30312Orientation.signs 32 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597)) = box30312_3_gram37_run32 := by decide +kernel

private def box30312_3_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_3_gram37_run32.bind (run row30312Orientation.signs 27 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492))).map Grid.toRows)
private def box30312_3_gram37_run64 : Option (Grid 12) := box30312_3_gram37_run64Rows.map Grid.ofRows
private theorem box30312_3_gram37_run64_eq : (box30312_3_gram37_run32.bind (run row30312Orientation.signs 27 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492)) = box30312_3_gram37_run64 := by decide +kernel

private theorem box30312_3_gram37_run : box30312_3_gram31_right.bind (run row30312Orientation.signs 91 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597b297b276a7b597b572b5b1a591a5a9752175703276b1425174b954b986a9b4a9b597b297a7b597b572a5b1a5a9759672ba61b597a7b597b5b1a5b59797b5b175) = box30312_3_gram37_run64 :=
  run_from_eq row30312Orientation.signs 32 59 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597b297b276a7b597b572b5b1a591a5a9752175703276b1425174b954b986a9b4a9b597b297a7b597b572a5b1a5a9759672ba61b597a7b597b5b1a5b59797b5b175 box30312_3_gram37_run0_eq (run_from_eq row30312Orientation.signs 32 27 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597 box30312_3_gram37_run32_eq (box30312_3_gram37_run64_eq))

def box30312_3_gram37 : Tree 12 := .close 91 0x82738743749243929372874274324271321042bab4a982a943a8a49892b782a6b27697b5a2b572b5a975a27598a476b2b492a4927492a392937231724271ba613120321092b7b597b29721a6b2763176a7b597b5a2b572b5a2957195a975617576b265b274926372b17276b14271ba6132703120b597b297b276a7b597b572b5b1a591a5a9752175703276b1425174b954b986a9b4a9b597b297a7b597b572a5b1a5a9759672ba61b597a7b597b5b1a5b59797b5b175
private theorem box30312_3_gram37_checked : box30312_3_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_3_gram37_run (by decide +kernel)

def box30312_3_gram31 : Tree 12 := .split 4 0x3270b27676516175 5 11 (-63937605559043) box30312_3_gram32 box30312_3_gram37
private theorem box30312_3_gram31_checked : box30312_3_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram31_run box30312_3_gram31_left_eq box30312_3_gram31_right_eq box30312_3_gram32_checked box30312_3_gram37_checked

def box30312_3_gram11 : Tree 12 := .split 0 0x0 5 6 (78817259376814) box30312_3_gram12 box30312_3_gram31
private theorem box30312_3_gram11_checked : box30312_3_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram11_run box30312_3_gram11_left_eq box30312_3_gram11_right_eq box30312_3_gram12_checked box30312_3_gram31_checked

def box30312_3_gram3 : Tree 12 := .split 0 0x0 1 6 (-37891682904820) box30312_3_gram4 box30312_3_gram11
private theorem box30312_3_gram3_checked : box30312_3_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_3_gram3_run box30312_3_gram3_left_eq box30312_3_gram3_right_eq box30312_3_gram4_checked box30312_3_gram11_checked

def box30312_3_gram1 : Tree 12 := .split 0 0x0 5 11 (-111046945961444) box30312_3_gram2 box30312_3_gram3
theorem box30312_3_gram1_checked : box30312_3_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_3_gram1_run box30312_3_gram1_left_eq box30312_3_gram1_right_eq box30312_3_gram2_checked box30312_3_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
