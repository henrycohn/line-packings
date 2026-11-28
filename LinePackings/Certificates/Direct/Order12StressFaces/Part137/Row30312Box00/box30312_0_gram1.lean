module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.Bounds

/-! # Gram checks for row 30312 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_0_gram1_run : box30312_0_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_0_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_0_gram0_left

private def box30312_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram0_left 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box30312_0_gram1_left : Option (Grid 12) := box30312_0_gram1_leftRows.map Grid.ofRows
private theorem box30312_0_gram1_left_eq : splitChild? row30312Orientation.signs box30312_0_gram0_left 0 0 5 11 (-108883598559678) false = box30312_0_gram1_left := by decide +kernel

private def box30312_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram0_left 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box30312_0_gram1_right : Option (Grid 12) := box30312_0_gram1_rightRows.map Grid.ofRows
private theorem box30312_0_gram1_right_eq : splitChild? row30312Orientation.signs box30312_0_gram0_left 0 0 5 11 (-108883598559678) true = box30312_0_gram1_right := by decide +kernel

private def box30312_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram1_left.bind (run row30312Orientation.signs 19 0xba91ba5191baa1b9b1a991b7a1b5b195a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75))).map Grid.toRows)
private def box30312_0_gram2_run0 : Option (Grid 12) := box30312_0_gram2_run0Rows.map Grid.ofRows
private theorem box30312_0_gram2_run0_eq : (box30312_0_gram1_left.bind (run row30312Orientation.signs 19 0xba91ba5191baa1b9b1a991b7a1b5b195a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75)) = box30312_0_gram2_run0 := by decide +kernel

private theorem box30312_0_gram2_run : box30312_0_gram1_left.bind (run row30312Orientation.signs 19 0xba91ba5191baa1b9b1a991b7a1b5b195a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75) = box30312_0_gram2_run0 :=
  box30312_0_gram2_run0_eq

def box30312_0_gram2 : Tree 12 := .close 19 0xba91ba5191baa1b9b1a991b7a1b5b195a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75
private theorem box30312_0_gram2_checked : box30312_0_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram2_run (by decide +kernel)

private theorem box30312_0_gram3_run : box30312_0_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_0_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_0_gram1_right

private def box30312_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram1_right 0 0 1 6 (-43442693508641) false).map Grid.toRows)
private def box30312_0_gram3_left : Option (Grid 12) := box30312_0_gram3_leftRows.map Grid.ofRows
private theorem box30312_0_gram3_left_eq : splitChild? row30312Orientation.signs box30312_0_gram1_right 0 0 1 6 (-43442693508641) false = box30312_0_gram3_left := by decide +kernel

private def box30312_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram1_right 0 0 1 6 (-43442693508641) true).map Grid.toRows)
private def box30312_0_gram3_right : Option (Grid 12) := box30312_0_gram3_rightRows.map Grid.ofRows
private theorem box30312_0_gram3_right_eq : splitChild? row30312Orientation.signs box30312_0_gram1_right 0 0 1 6 (-43442693508641) true = box30312_0_gram3_right := by decide +kernel

private def box30312_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram3_left.bind (run row30312Orientation.signs 6 0xb276a26576a16571617276a1))).map Grid.toRows)
private def box30312_0_gram4_run0 : Option (Grid 12) := box30312_0_gram4_run0Rows.map Grid.ofRows
private theorem box30312_0_gram4_run0_eq : (box30312_0_gram3_left.bind (run row30312Orientation.signs 6 0xb276a26576a16571617276a1)) = box30312_0_gram4_run0 := by decide +kernel

private theorem box30312_0_gram4_run : box30312_0_gram3_left.bind (run row30312Orientation.signs 6 0xb276a26576a16571617276a1) = box30312_0_gram4_run0 :=
  box30312_0_gram4_run0_eq

private def box30312_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram4_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box30312_0_gram4_left : Option (Grid 12) := box30312_0_gram4_leftRows.map Grid.ofRows
private theorem box30312_0_gram4_left_eq : splitChild? row30312Orientation.signs box30312_0_gram4_run0 0 0 5 11 (-61246738316794) false = box30312_0_gram4_left := by decide +kernel

private def box30312_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram4_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box30312_0_gram4_right : Option (Grid 12) := box30312_0_gram4_rightRows.map Grid.ofRows
private theorem box30312_0_gram4_right_eq : splitChild? row30312Orientation.signs box30312_0_gram4_run0 0 0 5 11 (-61246738316794) true = box30312_0_gram4_right := by decide +kernel

private def box30312_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_0_gram5_run0 : Option (Grid 12) := box30312_0_gram5_run0Rows.map Grid.ofRows
private theorem box30312_0_gram5_run0_eq : (box30312_0_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_0_gram5_run0 := by decide +kernel

private theorem box30312_0_gram5_run : box30312_0_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_0_gram5_run0 :=
  box30312_0_gram5_run0_eq

private def box30312_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram5_run0 0 0 5 6 (53038924424552) false).map Grid.toRows)
private def box30312_0_gram5_left : Option (Grid 12) := box30312_0_gram5_leftRows.map Grid.ofRows
private theorem box30312_0_gram5_left_eq : splitChild? row30312Orientation.signs box30312_0_gram5_run0 0 0 5 6 (53038924424552) false = box30312_0_gram5_left := by decide +kernel

private def box30312_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram5_run0 0 0 5 6 (53038924424552) true).map Grid.toRows)
private def box30312_0_gram5_right : Option (Grid 12) := box30312_0_gram5_rightRows.map Grid.ofRows
private theorem box30312_0_gram5_right_eq : splitChild? row30312Orientation.signs box30312_0_gram5_run0 0 0 5 6 (53038924424552) true = box30312_0_gram5_right := by decide +kernel

private def box30312_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram5_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_0_gram6_run0 : Option (Grid 12) := box30312_0_gram6_run0Rows.map Grid.ofRows
private theorem box30312_0_gram6_run0_eq : (box30312_0_gram5_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_0_gram6_run0 := by decide +kernel

private theorem box30312_0_gram6_run : box30312_0_gram5_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_0_gram6_run0 :=
  box30312_0_gram6_run0_eq

def box30312_0_gram6 : Tree 12 := .close 1 0xa265
private theorem box30312_0_gram6_checked : box30312_0_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram6_run (by decide +kernel)

private def box30312_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram5_right.bind (run row30312Orientation.signs 27 0x61946471964196ba74b9b4a6619464916471ba61975196ba74b964a99175b165716596a1a4916571ba619751765191756175b1657165))).map Grid.toRows)
private def box30312_0_gram7_run0 : Option (Grid 12) := box30312_0_gram7_run0Rows.map Grid.ofRows
private theorem box30312_0_gram7_run0_eq : (box30312_0_gram5_right.bind (run row30312Orientation.signs 27 0x61946471964196ba74b9b4a6619464916471ba61975196ba74b964a99175b165716596a1a4916571ba619751765191756175b1657165)) = box30312_0_gram7_run0 := by decide +kernel

private theorem box30312_0_gram7_run : box30312_0_gram5_right.bind (run row30312Orientation.signs 27 0x61946471964196ba74b9b4a6619464916471ba61975196ba74b964a99175b165716596a1a4916571ba619751765191756175b1657165) = box30312_0_gram7_run0 :=
  box30312_0_gram7_run0_eq

def box30312_0_gram7 : Tree 12 := .close 27 0x61946471964196ba74b9b4a6619464916471ba61975196ba74b964a99175b165716596a1a4916571ba619751765191756175b1657165
private theorem box30312_0_gram7_checked : box30312_0_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram7_run (by decide +kernel)

def box30312_0_gram5 : Tree 12 := .split 1 0xb195 5 6 (53038924424552) box30312_0_gram6 box30312_0_gram7
private theorem box30312_0_gram5_checked : box30312_0_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram5_run box30312_0_gram5_left_eq box30312_0_gram5_right_eq box30312_0_gram6_checked box30312_0_gram7_checked

private def box30312_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram4_right.bind (run row30312Orientation.signs 13 0xba52a2b1b2a1ba2121b5a1b2b1a2ba62b162b29721b697b5b175))).map Grid.toRows)
private def box30312_0_gram8_run0 : Option (Grid 12) := box30312_0_gram8_run0Rows.map Grid.ofRows
private theorem box30312_0_gram8_run0_eq : (box30312_0_gram4_right.bind (run row30312Orientation.signs 13 0xba52a2b1b2a1ba2121b5a1b2b1a2ba62b162b29721b697b5b175)) = box30312_0_gram8_run0 := by decide +kernel

private theorem box30312_0_gram8_run : box30312_0_gram4_right.bind (run row30312Orientation.signs 13 0xba52a2b1b2a1ba2121b5a1b2b1a2ba62b162b29721b697b5b175) = box30312_0_gram8_run0 :=
  box30312_0_gram8_run0_eq

def box30312_0_gram8 : Tree 12 := .close 13 0xba52a2b1b2a1ba2121b5a1b2b1a2ba62b162b29721b697b5b175
private theorem box30312_0_gram8_checked : box30312_0_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram8_run (by decide +kernel)

def box30312_0_gram4 : Tree 12 := .split 6 0xb276a26576a16571617276a1 5 11 (-61246738316794) box30312_0_gram5 box30312_0_gram8
private theorem box30312_0_gram4_checked : box30312_0_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram4_run box30312_0_gram4_left_eq box30312_0_gram4_right_eq box30312_0_gram5_checked box30312_0_gram8_checked

private def box30312_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram3_right.bind (run row30312Orientation.signs 2 0xb27676a1))).map Grid.toRows)
private def box30312_0_gram9_run0 : Option (Grid 12) := box30312_0_gram9_run0Rows.map Grid.ofRows
private theorem box30312_0_gram9_run0_eq : (box30312_0_gram3_right.bind (run row30312Orientation.signs 2 0xb27676a1)) = box30312_0_gram9_run0 := by decide +kernel

private theorem box30312_0_gram9_run : box30312_0_gram3_right.bind (run row30312Orientation.signs 2 0xb27676a1) = box30312_0_gram9_run0 :=
  box30312_0_gram9_run0_eq

private def box30312_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram9_run0 0 0 5 6 (76747774104204) false).map Grid.toRows)
private def box30312_0_gram9_left : Option (Grid 12) := box30312_0_gram9_leftRows.map Grid.ofRows
private theorem box30312_0_gram9_left_eq : splitChild? row30312Orientation.signs box30312_0_gram9_run0 0 0 5 6 (76747774104204) false = box30312_0_gram9_left := by decide +kernel

private def box30312_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram9_run0 0 0 5 6 (76747774104204) true).map Grid.toRows)
private def box30312_0_gram9_right : Option (Grid 12) := box30312_0_gram9_rightRows.map Grid.ofRows
private theorem box30312_0_gram9_right_eq : splitChild? row30312Orientation.signs box30312_0_gram9_run0 0 0 5 6 (76747774104204) true = box30312_0_gram9_right := by decide +kernel

private def box30312_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram9_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_0_gram10_run0 : Option (Grid 12) := box30312_0_gram10_run0Rows.map Grid.ofRows
private theorem box30312_0_gram10_run0_eq : (box30312_0_gram9_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_0_gram10_run0 := by decide +kernel

private theorem box30312_0_gram10_run : box30312_0_gram9_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_0_gram10_run0 :=
  box30312_0_gram10_run0_eq

private def box30312_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram10_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box30312_0_gram10_left : Option (Grid 12) := box30312_0_gram10_leftRows.map Grid.ofRows
private theorem box30312_0_gram10_left_eq : splitChild? row30312Orientation.signs box30312_0_gram10_run0 0 0 5 11 (-61246738316794) false = box30312_0_gram10_left := by decide +kernel

private def box30312_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram10_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box30312_0_gram10_right : Option (Grid 12) := box30312_0_gram10_rightRows.map Grid.ofRows
private theorem box30312_0_gram10_right_eq : splitChild? row30312Orientation.signs box30312_0_gram10_run0 0 0 5 11 (-61246738316794) true = box30312_0_gram10_right := by decide +kernel

private def box30312_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_0_gram11_run0 : Option (Grid 12) := box30312_0_gram11_run0Rows.map Grid.ofRows
private theorem box30312_0_gram11_run0_eq : (box30312_0_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_0_gram11_run0 := by decide +kernel

private theorem box30312_0_gram11_run : box30312_0_gram10_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_0_gram11_run0 :=
  box30312_0_gram11_run0_eq

private def box30312_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram11_run0 0 0 1 6 (-3604752069147) false).map Grid.toRows)
private def box30312_0_gram11_left : Option (Grid 12) := box30312_0_gram11_leftRows.map Grid.ofRows
private theorem box30312_0_gram11_left_eq : splitChild? row30312Orientation.signs box30312_0_gram11_run0 0 0 1 6 (-3604752069147) false = box30312_0_gram11_left := by decide +kernel

private def box30312_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram11_run0 0 0 1 6 (-3604752069147) true).map Grid.toRows)
private def box30312_0_gram11_right : Option (Grid 12) := box30312_0_gram11_rightRows.map Grid.ofRows
private theorem box30312_0_gram11_right_eq : splitChild? row30312Orientation.signs box30312_0_gram11_run0 0 0 1 6 (-3604752069147) true = box30312_0_gram11_right := by decide +kernel

private def box30312_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram11_left.bind (run row30312Orientation.signs 1 0x96a1))).map Grid.toRows)
private def box30312_0_gram12_run0 : Option (Grid 12) := box30312_0_gram12_run0Rows.map Grid.ofRows
private theorem box30312_0_gram12_run0_eq : (box30312_0_gram11_left.bind (run row30312Orientation.signs 1 0x96a1)) = box30312_0_gram12_run0 := by decide +kernel

private theorem box30312_0_gram12_run : box30312_0_gram11_left.bind (run row30312Orientation.signs 1 0x96a1) = box30312_0_gram12_run0 :=
  box30312_0_gram12_run0_eq

private def box30312_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram12_run0 0 0 5 6 (45600147262963) false).map Grid.toRows)
private def box30312_0_gram12_left : Option (Grid 12) := box30312_0_gram12_leftRows.map Grid.ofRows
private theorem box30312_0_gram12_left_eq : splitChild? row30312Orientation.signs box30312_0_gram12_run0 0 0 5 6 (45600147262963) false = box30312_0_gram12_left := by decide +kernel

private def box30312_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram12_run0 0 0 5 6 (45600147262963) true).map Grid.toRows)
private def box30312_0_gram12_right : Option (Grid 12) := box30312_0_gram12_rightRows.map Grid.ofRows
private theorem box30312_0_gram12_right_eq : splitChild? row30312Orientation.signs box30312_0_gram12_run0 0 0 5 6 (45600147262963) true = box30312_0_gram12_right := by decide +kernel

private def box30312_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram12_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_0_gram13_run0 : Option (Grid 12) := box30312_0_gram13_run0Rows.map Grid.ofRows
private theorem box30312_0_gram13_run0_eq : (box30312_0_gram12_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_0_gram13_run0 := by decide +kernel

private theorem box30312_0_gram13_run : box30312_0_gram12_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_0_gram13_run0 :=
  box30312_0_gram13_run0_eq

def box30312_0_gram13 : Tree 12 := .close 1 0xa652
private theorem box30312_0_gram13_checked : box30312_0_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram13_run (by decide +kernel)

private def box30312_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram12_right.bind (run row30312Orientation.signs 8 0xb372a052ba619051a265b16571655061))).map Grid.toRows)
private def box30312_0_gram14_run0 : Option (Grid 12) := box30312_0_gram14_run0Rows.map Grid.ofRows
private theorem box30312_0_gram14_run0_eq : (box30312_0_gram12_right.bind (run row30312Orientation.signs 8 0xb372a052ba619051a265b16571655061)) = box30312_0_gram14_run0 := by decide +kernel

private theorem box30312_0_gram14_run : box30312_0_gram12_right.bind (run row30312Orientation.signs 8 0xb372a052ba619051a265b16571655061) = box30312_0_gram14_run0 :=
  box30312_0_gram14_run0_eq

private def box30312_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram14_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box30312_0_gram14_left : Option (Grid 12) := box30312_0_gram14_leftRows.map Grid.ofRows
private theorem box30312_0_gram14_left_eq : splitChild? row30312Orientation.signs box30312_0_gram14_run0 0 0 5 11 (-85065168438236) false = box30312_0_gram14_left := by decide +kernel

private def box30312_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram14_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box30312_0_gram14_right : Option (Grid 12) := box30312_0_gram14_rightRows.map Grid.ofRows
private theorem box30312_0_gram14_right_eq : splitChild? row30312Orientation.signs box30312_0_gram14_run0 0 0 5 11 (-85065168438236) true = box30312_0_gram14_right := by decide +kernel

private def box30312_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram14_left.bind (run row30312Orientation.signs 32 0x937293424271321042ba74b9b4a9b2a974a843a8a498317672a5a795a97598a4a39293726372a7b176b1a4b131203210b4a9b276317621a542957195a9756372a7b176b154914271ba6174b993b797b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_0_gram15_run0 : Option (Grid 12) := box30312_0_gram15_run0Rows.map Grid.ofRows
private theorem box30312_0_gram15_run0_eq : (box30312_0_gram14_left.bind (run row30312Orientation.signs 32 0x937293424271321042ba74b9b4a9b2a974a843a8a498317672a5a795a97598a4a39293726372a7b176b1a4b131203210b4a9b276317621a542957195a9756372a7b176b154914271ba6174b993b797b5a1b591b5b195b165)) = box30312_0_gram15_run0 := by decide +kernel

private def box30312_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram15_run0.bind (run row30312Orientation.signs 12 0x937293424271321042ba74b9b4a9b2a974a843a8a4983176))).map Grid.toRows)
private def box30312_0_gram15_run32 : Option (Grid 12) := box30312_0_gram15_run32Rows.map Grid.ofRows
private theorem box30312_0_gram15_run32_eq : (box30312_0_gram15_run0.bind (run row30312Orientation.signs 12 0x937293424271321042ba74b9b4a9b2a974a843a8a4983176)) = box30312_0_gram15_run32 := by decide +kernel

private theorem box30312_0_gram15_run : box30312_0_gram14_left.bind (run row30312Orientation.signs 44 0x937293424271321042ba74b9b4a9b2a974a843a8a498317672a5a795a97598a4a39293726372a7b176b1a4b131203210b4a9b276317621a542957195a9756372a7b176b154914271ba6174b993b797b5a1b591b5b195b165) = box30312_0_gram15_run32 :=
  run_from_eq row30312Orientation.signs 32 12 0x937293424271321042ba74b9b4a9b2a974a843a8a498317672a5a795a97598a4a39293726372a7b176b1a4b131203210b4a9b276317621a542957195a9756372a7b176b154914271ba6174b993b797b5a1b591b5b195b165 box30312_0_gram15_run0_eq (box30312_0_gram15_run32_eq)

def box30312_0_gram15 : Tree 12 := .close 44 0x937293424271321042ba74b9b4a9b2a974a843a8a498317672a5a795a97598a4a39293726372a7b176b1a4b131203210b4a9b276317621a542957195a9756372a7b176b154914271ba6174b993b797b5a1b591b5b195b165
private theorem box30312_0_gram15_checked : box30312_0_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram15_run (by decide +kernel)

private def box30312_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram14_right.bind (run row30312Orientation.signs 13 0x82a6a09290a1549174b986a964a9b2a9a9b697b596b591b5b195))).map Grid.toRows)
private def box30312_0_gram16_run0 : Option (Grid 12) := box30312_0_gram16_run0Rows.map Grid.ofRows
private theorem box30312_0_gram16_run0_eq : (box30312_0_gram14_right.bind (run row30312Orientation.signs 13 0x82a6a09290a1549174b986a964a9b2a9a9b697b596b591b5b195)) = box30312_0_gram16_run0 := by decide +kernel

private theorem box30312_0_gram16_run : box30312_0_gram14_right.bind (run row30312Orientation.signs 13 0x82a6a09290a1549174b986a964a9b2a9a9b697b596b591b5b195) = box30312_0_gram16_run0 :=
  box30312_0_gram16_run0_eq

private def box30312_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram16_run0 0 0 1 6 (-23523722788894) false).map Grid.toRows)
private def box30312_0_gram16_left : Option (Grid 12) := box30312_0_gram16_leftRows.map Grid.ofRows
private theorem box30312_0_gram16_left_eq : splitChild? row30312Orientation.signs box30312_0_gram16_run0 0 0 1 6 (-23523722788894) false = box30312_0_gram16_left := by decide +kernel

private def box30312_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram16_run0 0 0 1 6 (-23523722788894) true).map Grid.toRows)
private def box30312_0_gram16_right : Option (Grid 12) := box30312_0_gram16_rightRows.map Grid.ofRows
private theorem box30312_0_gram16_right_eq : splitChild? row30312Orientation.signs box30312_0_gram16_run0 0 0 1 6 (-23523722788894) true = box30312_0_gram16_right := by decide +kernel

private def box30312_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram16_left.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a49892b621b6b4a6b26598a47492706270a160a1647142717451425196ba21b6b2a6b2a57492a09276b190a1a49154914271ba61a761425121b691b5b16571652165))).map Grid.toRows)
private def box30312_0_gram17_run0 : Option (Grid 12) := box30312_0_gram17_run0Rows.map Grid.ofRows
private theorem box30312_0_gram17_run0_eq : (box30312_0_gram16_left.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a49892b621b6b4a6b26598a47492706270a160a1647142717451425196ba21b6b2a6b2a57492a09276b190a1a49154914271ba61a761425121b691b5b16571652165)) = box30312_0_gram17_run0 := by decide +kernel

private def box30312_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram17_run0.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a498))).map Grid.toRows)
private def box30312_0_gram17_run32 : Option (Grid 12) := box30312_0_gram17_run32Rows.map Grid.ofRows
private theorem box30312_0_gram17_run32_eq : (box30312_0_gram17_run0.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a498)) = box30312_0_gram17_run32 := by decide +kernel

private def box30312_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram17_run32.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a681949864))).map Grid.toRows)
private def box30312_0_gram17_run64 : Option (Grid 12) := box30312_0_gram17_run64Rows.map Grid.ofRows
private theorem box30312_0_gram17_run64_eq : (box30312_0_gram17_run32.bind (run row30312Orientation.signs 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a681949864)) = box30312_0_gram17_run64 := by decide +kernel

private theorem box30312_0_gram17_run : box30312_0_gram16_left.bind (run row30312Orientation.signs 96 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a49892b621b6b4a6b26598a47492706270a160a1647142717451425196ba21b6b2a6b2a57492a09276b190a1a49154914271ba61a761425121b691b5b16571652165) = box30312_0_gram17_run64 :=
  run_from_eq row30312Orientation.signs 32 64 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a49892b621b6b4a6b26598a47492706270a160a1647142717451425196ba21b6b2a6b2a57492a09276b190a1a49154914271ba61a761425121b691b5b16571652165 box30312_0_gram17_run0_eq (run_from_eq row30312Orientation.signs 32 32 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a498 box30312_0_gram17_run32_eq (box30312_0_gram17_run64_eq))

def box30312_0_gram17 : Tree 12 := .close 96 0x803180213120321081ba21bab8a9a1b8b1a831a821b6b8a682a681a6b1958694819491849864867281729832873264718761321074b9b8a982a9b4a6819498648273a3929372317264718761321074b9b4a6819431726471321074b9a498b4a63176986463726471321074b9a49893b7b4a63176986463726471327074b9a49892b621b6b4a6b26598a47492706270a160a1647142717451425196ba21b6b2a6b2a57492a09276b190a1a49154914271ba61a761425121b691b5b16571652165
private theorem box30312_0_gram17_checked : box30312_0_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram17_run (by decide +kernel)

private def box30312_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram16_right.bind (run row30312Orientation.signs 32 0x81a68194918498328631321082a681a6819493726372317298328631321082a693726372317286313210819463723172321093b792b691763176b26563723120321096ba81bab8a9b2a621a63176b2a572a5637276b1ba61a761))).map Grid.toRows)
private def box30312_0_gram18_run0 : Option (Grid 12) := box30312_0_gram18_run0Rows.map Grid.ofRows
private theorem box30312_0_gram18_run0_eq : (box30312_0_gram16_right.bind (run row30312Orientation.signs 32 0x81a68194918498328631321082a681a6819493726372317298328631321082a693726372317286313210819463723172321093b792b691763176b26563723120321096ba81bab8a9b2a621a63176b2a572a5637276b1ba61a761)) = box30312_0_gram18_run0 := by decide +kernel

private def box30312_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram18_run0.bind (run row30312Orientation.signs 13 0x81a68194918498328631321082a681a681949372637231729832))).map Grid.toRows)
private def box30312_0_gram18_run32 : Option (Grid 12) := box30312_0_gram18_run32Rows.map Grid.ofRows
private theorem box30312_0_gram18_run32_eq : (box30312_0_gram18_run0.bind (run row30312Orientation.signs 13 0x81a68194918498328631321082a681a681949372637231729832)) = box30312_0_gram18_run32 := by decide +kernel

private theorem box30312_0_gram18_run : box30312_0_gram16_right.bind (run row30312Orientation.signs 45 0x81a68194918498328631321082a681a6819493726372317298328631321082a693726372317286313210819463723172321093b792b691763176b26563723120321096ba81bab8a9b2a621a63176b2a572a5637276b1ba61a761) = box30312_0_gram18_run32 :=
  run_from_eq row30312Orientation.signs 32 13 0x81a68194918498328631321082a681a6819493726372317298328631321082a693726372317286313210819463723172321093b792b691763176b26563723120321096ba81bab8a9b2a621a63176b2a572a5637276b1ba61a761 box30312_0_gram18_run0_eq (box30312_0_gram18_run32_eq)

def box30312_0_gram18 : Tree 12 := .close 45 0x81a68194918498328631321082a681a6819493726372317298328631321082a693726372317286313210819463723172321093b792b691763176b26563723120321096ba81bab8a9b2a621a63176b2a572a5637276b1ba61a761
private theorem box30312_0_gram18_checked : box30312_0_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram18_run (by decide +kernel)

def box30312_0_gram16 : Tree 12 := .split 13 0x82a6a09290a1549174b986a964a9b2a9a9b697b596b591b5b195 1 6 (-23523722788894) box30312_0_gram17 box30312_0_gram18
private theorem box30312_0_gram16_checked : box30312_0_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram16_run box30312_0_gram16_left_eq box30312_0_gram16_right_eq box30312_0_gram17_checked box30312_0_gram18_checked

def box30312_0_gram14 : Tree 12 := .split 8 0xb372a052ba619051a265b16571655061 5 11 (-85065168438236) box30312_0_gram15 box30312_0_gram16
private theorem box30312_0_gram14_checked : box30312_0_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram14_run box30312_0_gram14_left_eq box30312_0_gram14_right_eq box30312_0_gram15_checked box30312_0_gram16_checked

def box30312_0_gram12 : Tree 12 := .split 1 0x96a1 5 6 (45600147262963) box30312_0_gram13 box30312_0_gram14
private theorem box30312_0_gram12_checked : box30312_0_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram12_run box30312_0_gram12_left_eq box30312_0_gram12_right_eq box30312_0_gram13_checked box30312_0_gram14_checked

private def box30312_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram11_right.bind (run row30312Orientation.signs 8 0x3270312070323270702121a672a5a761))).map Grid.toRows)
private def box30312_0_gram19_run0 : Option (Grid 12) := box30312_0_gram19_run0Rows.map Grid.ofRows
private theorem box30312_0_gram19_run0_eq : (box30312_0_gram11_right.bind (run row30312Orientation.signs 8 0x3270312070323270702121a672a5a761)) = box30312_0_gram19_run0 := by decide +kernel

private theorem box30312_0_gram19_run : box30312_0_gram11_right.bind (run row30312Orientation.signs 8 0x3270312070323270702121a672a5a761) = box30312_0_gram19_run0 :=
  box30312_0_gram19_run0_eq

private def box30312_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram19_run0 0 0 5 11 (-85065168438236) false).map Grid.toRows)
private def box30312_0_gram19_left : Option (Grid 12) := box30312_0_gram19_leftRows.map Grid.ofRows
private theorem box30312_0_gram19_left_eq : splitChild? row30312Orientation.signs box30312_0_gram19_run0 0 0 5 11 (-85065168438236) false = box30312_0_gram19_left := by decide +kernel

private def box30312_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram19_run0 0 0 5 11 (-85065168438236) true).map Grid.toRows)
private def box30312_0_gram19_right : Option (Grid 12) := box30312_0_gram19_rightRows.map Grid.ofRows
private theorem box30312_0_gram19_right_eq : splitChild? row30312Orientation.signs box30312_0_gram19_run0 0 0 5 11 (-85065168438236) true = box30312_0_gram19_right := by decide +kernel

private def box30312_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram19_left.bind (run row30312Orientation.signs 24 0xa39898a4a384a39243929372a4b14251321042bab4a931767195a975637276b154914271ba6193b797b591b5b1a5b195))).map Grid.toRows)
private def box30312_0_gram20_run0 : Option (Grid 12) := box30312_0_gram20_run0Rows.map Grid.ofRows
private theorem box30312_0_gram20_run0_eq : (box30312_0_gram19_left.bind (run row30312Orientation.signs 24 0xa39898a4a384a39243929372a4b14251321042bab4a931767195a975637276b154914271ba6193b797b591b5b1a5b195)) = box30312_0_gram20_run0 := by decide +kernel

private theorem box30312_0_gram20_run : box30312_0_gram19_left.bind (run row30312Orientation.signs 24 0xa39898a4a384a39243929372a4b14251321042bab4a931767195a975637276b154914271ba6193b797b591b5b1a5b195) = box30312_0_gram20_run0 :=
  box30312_0_gram20_run0_eq

def box30312_0_gram20 : Tree 12 := .close 24 0xa39898a4a384a39243929372a4b14251321042bab4a931767195a975637276b154914271ba6193b797b591b5b1a5b195
private theorem box30312_0_gram20_checked : box30312_0_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram20_run (by decide +kernel)

private def box30312_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram19_right.bind (run row30312Orientation.signs 32 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293937231728631312032106372317276b13120321081bab8a982a9b16531723120321031723120321065b931723120321096ba31769675637276b1ba6197b5b165))).map Grid.toRows)
private def box30312_0_gram21_run0 : Option (Grid 12) := box30312_0_gram21_run0Rows.map Grid.ofRows
private theorem box30312_0_gram21_run0_eq : (box30312_0_gram19_right.bind (run row30312Orientation.signs 32 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293937231728631312032106372317276b13120321081bab8a982a9b16531723120321031723120321065b931723120321096ba31769675637276b1ba6197b5b165)) = box30312_0_gram21_run0 := by decide +kernel

private def box30312_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram21_run0.bind (run row30312Orientation.signs 20 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293))).map Grid.toRows)
private def box30312_0_gram21_run32 : Option (Grid 12) := box30312_0_gram21_run32Rows.map Grid.ofRows
private theorem box30312_0_gram21_run32_eq : (box30312_0_gram21_run0.bind (run row30312Orientation.signs 20 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293)) = box30312_0_gram21_run32 := by decide +kernel

private theorem box30312_0_gram21_run : box30312_0_gram19_right.bind (run row30312Orientation.signs 52 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293937231728631312032106372317276b13120321081bab8a982a9b16531723120321031723120321065b931723120321096ba31769675637276b1ba6197b5b165) = box30312_0_gram21_run32 :=
  run_from_eq row30312Orientation.signs 32 20 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293937231728631312032106372317276b13120321081bab8a982a9b16531723120321031723120321065b931723120321096ba31769675637276b1ba6197b5b165 box30312_0_gram21_run0_eq (box30312_0_gram21_run32_eq)

def box30312_0_gram21 : Tree 12 := .close 52 0x9184983282a681a693728671321092b6b2a6b2a5a2658194317298328732321065b982a696b58293937231728631312032106372317276b13120321081bab8a982a9b16531723120321031723120321065b931723120321096ba31769675637276b1ba6197b5b165
private theorem box30312_0_gram21_checked : box30312_0_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram21_run (by decide +kernel)

def box30312_0_gram19 : Tree 12 := .split 8 0x3270312070323270702121a672a5a761 5 11 (-85065168438236) box30312_0_gram20 box30312_0_gram21
private theorem box30312_0_gram19_checked : box30312_0_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram19_run box30312_0_gram19_left_eq box30312_0_gram19_right_eq box30312_0_gram20_checked box30312_0_gram21_checked

def box30312_0_gram11 : Tree 12 := .split 2 0xb1a5b195 1 6 (-3604752069147) box30312_0_gram12 box30312_0_gram19
private theorem box30312_0_gram11_checked : box30312_0_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram11_run box30312_0_gram11_left_eq box30312_0_gram11_right_eq box30312_0_gram12_checked box30312_0_gram19_checked

private def box30312_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram10_right.bind (run row30312Orientation.signs 18 0xa26565b265b7b297b27697b576b5a2b572b5b2a572a5ba62b597b297a7b597b5b59797b5))).map Grid.toRows)
private def box30312_0_gram22_run0 : Option (Grid 12) := box30312_0_gram22_run0Rows.map Grid.ofRows
private theorem box30312_0_gram22_run0_eq : (box30312_0_gram10_right.bind (run row30312Orientation.signs 18 0xa26565b265b7b297b27697b576b5a2b572b5b2a572a5ba62b597b297a7b597b5b59797b5)) = box30312_0_gram22_run0 := by decide +kernel

private theorem box30312_0_gram22_run : box30312_0_gram10_right.bind (run row30312Orientation.signs 18 0xa26565b265b7b297b27697b576b5a2b572b5b2a572a5ba62b597b297a7b597b5b59797b5) = box30312_0_gram22_run0 :=
  box30312_0_gram22_run0_eq

def box30312_0_gram22 : Tree 12 := .close 18 0xa26565b265b7b297b27697b576b5a2b572b5b2a572a5ba62b597b297a7b597b5b59797b5
private theorem box30312_0_gram22_checked : box30312_0_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram22_run (by decide +kernel)

def box30312_0_gram10 : Tree 12 := .split 1 0xa265 5 11 (-61246738316794) box30312_0_gram11 box30312_0_gram22
private theorem box30312_0_gram10_checked : box30312_0_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram10_run box30312_0_gram10_left_eq box30312_0_gram10_right_eq box30312_0_gram11_checked box30312_0_gram22_checked

private def box30312_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651))).map Grid.toRows)
private def box30312_0_gram23_run0 : Option (Grid 12) := box30312_0_gram23_run0Rows.map Grid.ofRows
private theorem box30312_0_gram23_run0_eq : (box30312_0_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651)) = box30312_0_gram23_run0 := by decide +kernel

private theorem box30312_0_gram23_run : box30312_0_gram9_right.bind (run row30312Orientation.signs 3 0xb27661757651) = box30312_0_gram23_run0 :=
  box30312_0_gram23_run0_eq

private def box30312_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram23_run0 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box30312_0_gram23_left : Option (Grid 12) := box30312_0_gram23_leftRows.map Grid.ofRows
private theorem box30312_0_gram23_left_eq : splitChild? row30312Orientation.signs box30312_0_gram23_run0 0 0 5 11 (-61246738316794) false = box30312_0_gram23_left := by decide +kernel

private def box30312_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram23_run0 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box30312_0_gram23_right : Option (Grid 12) := box30312_0_gram23_rightRows.map Grid.ofRows
private theorem box30312_0_gram23_right_eq : splitChild? row30312Orientation.signs box30312_0_gram23_run0 0 0 5 11 (-61246738316794) true = box30312_0_gram23_right := by decide +kernel

private def box30312_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram23_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_0_gram24_run0 : Option (Grid 12) := box30312_0_gram24_run0Rows.map Grid.ofRows
private theorem box30312_0_gram24_run0_eq : (box30312_0_gram23_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_0_gram24_run0 := by decide +kernel

private theorem box30312_0_gram24_run : box30312_0_gram23_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_0_gram24_run0 :=
  box30312_0_gram24_run0_eq

private def box30312_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram24_run0 0 0 1 6 (1185777862735) false).map Grid.toRows)
private def box30312_0_gram24_left : Option (Grid 12) := box30312_0_gram24_leftRows.map Grid.ofRows
private theorem box30312_0_gram24_left_eq : splitChild? row30312Orientation.signs box30312_0_gram24_run0 0 0 1 6 (1185777862735) false = box30312_0_gram24_left := by decide +kernel

private def box30312_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram24_run0 0 0 1 6 (1185777862735) true).map Grid.toRows)
private def box30312_0_gram24_right : Option (Grid 12) := box30312_0_gram24_rightRows.map Grid.ofRows
private theorem box30312_0_gram24_right_eq : splitChild? row30312Orientation.signs box30312_0_gram24_run0 0 0 1 6 (1185777862735) true = box30312_0_gram24_right := by decide +kernel

private def box30312_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram24_left.bind (run row30312Orientation.signs 32 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a3929372637276b1a491321081bab8a9b1a9a49893b73176217672a5a265b165b372637276b16571ba61a7619751312032103176217672a59175a265b1657165637265717651))).map Grid.toRows)
private def box30312_0_gram25_run0 : Option (Grid 12) := box30312_0_gram25_run0Rows.map Grid.ofRows
private theorem box30312_0_gram25_run0_eq : (box30312_0_gram24_left.bind (run row30312Orientation.signs 32 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a3929372637276b1a491321081bab8a9b1a9a49893b73176217672a5a265b165b372637276b16571ba61a7619751312032103176217672a59175a265b1657165637265717651)) = box30312_0_gram25_run0 := by decide +kernel

private def box30312_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram25_run0.bind (run row30312Orientation.signs 32 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a39293726372))).map Grid.toRows)
private def box30312_0_gram25_run32 : Option (Grid 12) := box30312_0_gram25_run32Rows.map Grid.ofRows
private theorem box30312_0_gram25_run32_eq : (box30312_0_gram25_run0.bind (run row30312Orientation.signs 32 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a39293726372)) = box30312_0_gram25_run32 := by decide +kernel

private def box30312_0_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram25_run32.bind (run row30312Orientation.signs 9 0x817661b5b195719571658194918498328732))).map Grid.toRows)
private def box30312_0_gram25_run64 : Option (Grid 12) := box30312_0_gram25_run64Rows.map Grid.ofRows
private theorem box30312_0_gram25_run64_eq : (box30312_0_gram25_run32.bind (run row30312Orientation.signs 9 0x817661b5b195719571658194918498328732)) = box30312_0_gram25_run64 := by decide +kernel

private theorem box30312_0_gram25_run : box30312_0_gram24_left.bind (run row30312Orientation.signs 73 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a3929372637276b1a491321081bab8a9b1a9a49893b73176217672a5a265b165b372637276b16571ba61a7619751312032103176217672a59175a265b1657165637265717651) = box30312_0_gram25_run64 :=
  run_from_eq row30312Orientation.signs 32 41 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a3929372637276b1a491321081bab8a9b1a9a49893b73176217672a5a265b165b372637276b16571ba61a7619751312032103176217672a59175a265b1657165637265717651 box30312_0_gram25_run0_eq (run_from_eq row30312Orientation.signs 32 9 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a39293726372 box30312_0_gram25_run32_eq (box30312_0_gram25_run64_eq))

def box30312_0_gram25 : Tree 12 := .close 73 0x817661b5b19571957165819491849832873276b16571321081bab8a9b1a9b8a682a63176217672a59175827393726372ba61a7618761b561934186313120321043a831762176716598a48194a3929372637276b1a491321081bab8a9b1a9a49893b73176217672a5a265b165b372637276b16571ba61a7619751312032103176217672a59175a265b1657165637265717651
private theorem box30312_0_gram25_checked : box30312_0_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram25_run (by decide +kernel)

private def box30312_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram24_right.bind (run row30312Orientation.signs 32 0x637231723210317232103172321096ba31723120321031723210317663723120321093b73176b372637276b1ba613270b1a97032ba61327070213120b1a921a672a5a9756571ba61a761))).map Grid.toRows)
private def box30312_0_gram26_run0 : Option (Grid 12) := box30312_0_gram26_run0Rows.map Grid.ofRows
private theorem box30312_0_gram26_run0_eq : (box30312_0_gram24_right.bind (run row30312Orientation.signs 32 0x637231723210317232103172321096ba31723120321031723210317663723120321093b73176b372637276b1ba613270b1a97032ba61327070213120b1a921a672a5a9756571ba61a761)) = box30312_0_gram26_run0 := by decide +kernel

private def box30312_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram26_run0.bind (run row30312Orientation.signs 5 0x63723172321031723210))).map Grid.toRows)
private def box30312_0_gram26_run32 : Option (Grid 12) := box30312_0_gram26_run32Rows.map Grid.ofRows
private theorem box30312_0_gram26_run32_eq : (box30312_0_gram26_run0.bind (run row30312Orientation.signs 5 0x63723172321031723210)) = box30312_0_gram26_run32 := by decide +kernel

private theorem box30312_0_gram26_run : box30312_0_gram24_right.bind (run row30312Orientation.signs 37 0x637231723210317232103172321096ba31723120321031723210317663723120321093b73176b372637276b1ba613270b1a97032ba61327070213120b1a921a672a5a9756571ba61a761) = box30312_0_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 5 0x637231723210317232103172321096ba31723120321031723210317663723120321093b73176b372637276b1ba613270b1a97032ba61327070213120b1a921a672a5a9756571ba61a761 box30312_0_gram26_run0_eq (box30312_0_gram26_run32_eq)

private def box30312_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram26_run32 0 0 5 6 (105461073734003) false).map Grid.toRows)
private def box30312_0_gram26_left : Option (Grid 12) := box30312_0_gram26_leftRows.map Grid.ofRows
private theorem box30312_0_gram26_left_eq : splitChild? row30312Orientation.signs box30312_0_gram26_run32 0 0 5 6 (105461073734003) false = box30312_0_gram26_left := by decide +kernel

private def box30312_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram26_run32 0 0 5 6 (105461073734003) true).map Grid.toRows)
private def box30312_0_gram26_right : Option (Grid 12) := box30312_0_gram26_rightRows.map Grid.ofRows
private theorem box30312_0_gram26_right_eq : splitChild? row30312Orientation.signs box30312_0_gram26_run32 0 0 5 6 (105461073734003) true = box30312_0_gram26_right := by decide +kernel

private def box30312_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram26_left.bind (run row30312Orientation.signs 26 0x86a1863181bab8a9b1a9a97581949832ba61a76193613120321093a882a6a265b16571652165a392937231726152863131203210))).map Grid.toRows)
private def box30312_0_gram27_run0 : Option (Grid 12) := box30312_0_gram27_run0Rows.map Grid.ofRows
private theorem box30312_0_gram27_run0_eq : (box30312_0_gram26_left.bind (run row30312Orientation.signs 26 0x86a1863181bab8a9b1a9a97581949832ba61a76193613120321093a882a6a265b16571652165a392937231726152863131203210)) = box30312_0_gram27_run0 := by decide +kernel

private theorem box30312_0_gram27_run : box30312_0_gram26_left.bind (run row30312Orientation.signs 26 0x86a1863181bab8a9b1a9a97581949832ba61a76193613120321093a882a6a265b16571652165a392937231726152863131203210) = box30312_0_gram27_run0 :=
  box30312_0_gram27_run0_eq

def box30312_0_gram27 : Tree 12 := .close 26 0x86a1863181bab8a9b1a9a97581949832ba61a76193613120321093a882a6a265b16571652165a392937231726152863131203210
private theorem box30312_0_gram27_checked : box30312_0_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram27_run (by decide +kernel)

private def box30312_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram26_right.bind (run row30312Orientation.signs 9 0x918481729832873282a6a265937286318230))).map Grid.toRows)
private def box30312_0_gram28_run0 : Option (Grid 12) := box30312_0_gram28_run0Rows.map Grid.ofRows
private theorem box30312_0_gram28_run0_eq : (box30312_0_gram26_right.bind (run row30312Orientation.signs 9 0x918481729832873282a6a265937286318230)) = box30312_0_gram28_run0 := by decide +kernel

private theorem box30312_0_gram28_run : box30312_0_gram26_right.bind (run row30312Orientation.signs 9 0x918481729832873282a6a265937286318230) = box30312_0_gram28_run0 :=
  box30312_0_gram28_run0_eq

def box30312_0_gram28 : Tree 12 := .close 9 0x918481729832873282a6a265937286318230
private theorem box30312_0_gram28_checked : box30312_0_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram28_run (by decide +kernel)

def box30312_0_gram26 : Tree 12 := .split 37 0x637231723210317232103172321096ba31723120321031723210317663723120321093b73176b372637276b1ba613270b1a97032ba61327070213120b1a921a672a5a9756571ba61a761 5 6 (105461073734003) box30312_0_gram27 box30312_0_gram28
private theorem box30312_0_gram26_checked : box30312_0_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram26_run box30312_0_gram26_left_eq box30312_0_gram26_right_eq box30312_0_gram27_checked box30312_0_gram28_checked

def box30312_0_gram24 : Tree 12 := .split 2 0xb1a5b195 1 6 (1185777862735) box30312_0_gram25 box30312_0_gram26
private theorem box30312_0_gram24_checked : box30312_0_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram24_run box30312_0_gram24_left_eq box30312_0_gram24_right_eq box30312_0_gram25_checked box30312_0_gram26_checked

private def box30312_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram23_right.bind (run row30312Orientation.signs 32 0x71b2b152b29721a6b276a2b572b5a295a9756175716576b265b265b1ba61b597b297b276a7b597b572b56175b16576b265b265b1b597b29797b572b572a5b1a5b597b297a7b597b5b59797b5b175))).map Grid.toRows)
private def box30312_0_gram29_run0 : Option (Grid 12) := box30312_0_gram29_run0Rows.map Grid.ofRows
private theorem box30312_0_gram29_run0_eq : (box30312_0_gram23_right.bind (run row30312Orientation.signs 32 0x71b2b152b29721a6b276a2b572b5a295a9756175716576b265b265b1ba61b597b297b276a7b597b572b56175b16576b265b265b1b597b29797b572b572a5b1a5b597b297a7b597b5b59797b5b175)) = box30312_0_gram29_run0 := by decide +kernel

private def box30312_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram29_run0.bind (run row30312Orientation.signs 7 0x71b2b152b29721a6b276a2b572b5))).map Grid.toRows)
private def box30312_0_gram29_run32 : Option (Grid 12) := box30312_0_gram29_run32Rows.map Grid.ofRows
private theorem box30312_0_gram29_run32_eq : (box30312_0_gram29_run0.bind (run row30312Orientation.signs 7 0x71b2b152b29721a6b276a2b572b5)) = box30312_0_gram29_run32 := by decide +kernel

private theorem box30312_0_gram29_run : box30312_0_gram23_right.bind (run row30312Orientation.signs 39 0x71b2b152b29721a6b276a2b572b5a295a9756175716576b265b265b1ba61b597b297b276a7b597b572b56175b16576b265b265b1b597b29797b572b572a5b1a5b597b297a7b597b5b59797b5b175) = box30312_0_gram29_run32 :=
  run_from_eq row30312Orientation.signs 32 7 0x71b2b152b29721a6b276a2b572b5a295a9756175716576b265b265b1ba61b597b297b276a7b597b572b56175b16576b265b265b1b597b29797b572b572a5b1a5b597b297a7b597b5b59797b5b175 box30312_0_gram29_run0_eq (box30312_0_gram29_run32_eq)

def box30312_0_gram29 : Tree 12 := .close 39 0x71b2b152b29721a6b276a2b572b5a295a9756175716576b265b265b1ba61b597b297b276a7b597b572b56175b16576b265b265b1b597b29797b572b572a5b1a5b597b297a7b597b5b59797b5b175
private theorem box30312_0_gram29_checked : box30312_0_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram29_run (by decide +kernel)

def box30312_0_gram23 : Tree 12 := .split 3 0xb27661757651 5 11 (-61246738316794) box30312_0_gram24 box30312_0_gram29
private theorem box30312_0_gram23_checked : box30312_0_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram23_run box30312_0_gram23_left_eq box30312_0_gram23_right_eq box30312_0_gram24_checked box30312_0_gram29_checked

def box30312_0_gram9 : Tree 12 := .split 2 0xb27676a1 5 6 (76747774104204) box30312_0_gram10 box30312_0_gram23
private theorem box30312_0_gram9_checked : box30312_0_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram9_run box30312_0_gram9_left_eq box30312_0_gram9_right_eq box30312_0_gram10_checked box30312_0_gram23_checked

def box30312_0_gram3 : Tree 12 := .split 0 0x0 1 6 (-43442693508641) box30312_0_gram4 box30312_0_gram9
private theorem box30312_0_gram3_checked : box30312_0_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram3_run box30312_0_gram3_left_eq box30312_0_gram3_right_eq box30312_0_gram4_checked box30312_0_gram9_checked

def box30312_0_gram1 : Tree 12 := .split 0 0x0 5 11 (-108883598559678) box30312_0_gram2 box30312_0_gram3
theorem box30312_0_gram1_checked : box30312_0_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_0_gram1_run box30312_0_gram1_left_eq box30312_0_gram1_right_eq box30312_0_gram2_checked box30312_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
