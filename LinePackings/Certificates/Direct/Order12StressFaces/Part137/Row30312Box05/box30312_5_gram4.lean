module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box05.Bounds

/-! # Gram checks for row 30312 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram3_left.bind (run row30312Orientation.signs 4 0xb276b16565717651))).map Grid.toRows)
private def box30312_5_gram4_run0 : Option (Grid 12) := box30312_5_gram4_run0Rows.map Grid.ofRows
private theorem box30312_5_gram4_run0_eq : (box30312_5_gram3_left.bind (run row30312Orientation.signs 4 0xb276b16565717651)) = box30312_5_gram4_run0 := by decide +kernel

private theorem box30312_5_gram4_run : box30312_5_gram3_left.bind (run row30312Orientation.signs 4 0xb276b16565717651) = box30312_5_gram4_run0 :=
  box30312_5_gram4_run0_eq

private def box30312_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram4_run0 0 0 5 11 (-65738790323292) false).map Grid.toRows)
private def box30312_5_gram4_left : Option (Grid 12) := box30312_5_gram4_leftRows.map Grid.ofRows
private theorem box30312_5_gram4_left_eq : splitChild? row30312Orientation.signs box30312_5_gram4_run0 0 0 5 11 (-65738790323292) false = box30312_5_gram4_left := by decide +kernel

private def box30312_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram4_run0 0 0 5 11 (-65738790323292) true).map Grid.toRows)
private def box30312_5_gram4_right : Option (Grid 12) := box30312_5_gram4_rightRows.map Grid.ofRows
private theorem box30312_5_gram4_right_eq : splitChild? row30312Orientation.signs box30312_5_gram4_run0 0 0 5 11 (-65738790323292) true = box30312_5_gram4_right := by decide +kernel

private def box30312_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_5_gram5_run0 : Option (Grid 12) := box30312_5_gram5_run0Rows.map Grid.ofRows
private theorem box30312_5_gram5_run0_eq : (box30312_5_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_5_gram5_run0 := by decide +kernel

private theorem box30312_5_gram5_run : box30312_5_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_5_gram5_run0 :=
  box30312_5_gram5_run0_eq

private def box30312_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram5_run0 0 0 1 6 (-72736307699409) false).map Grid.toRows)
private def box30312_5_gram5_left : Option (Grid 12) := box30312_5_gram5_leftRows.map Grid.ofRows
private theorem box30312_5_gram5_left_eq : splitChild? row30312Orientation.signs box30312_5_gram5_run0 0 0 1 6 (-72736307699409) false = box30312_5_gram5_left := by decide +kernel

private def box30312_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram5_run0 0 0 1 6 (-72736307699409) true).map Grid.toRows)
private def box30312_5_gram5_right : Option (Grid 12) := box30312_5_gram5_rightRows.map Grid.ofRows
private theorem box30312_5_gram5_right_eq : splitChild? row30312Orientation.signs box30312_5_gram5_run0 0 0 1 6 (-72736307699409) true = box30312_5_gram5_right := by decide +kernel

private def box30312_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram5_left.bind (run row30312Orientation.signs 7 0xba2121b6b276ba62b162b2617651))).map Grid.toRows)
private def box30312_5_gram6_run0 : Option (Grid 12) := box30312_5_gram6_run0Rows.map Grid.ofRows
private theorem box30312_5_gram6_run0_eq : (box30312_5_gram5_left.bind (run row30312Orientation.signs 7 0xba2121b6b276ba62b162b2617651)) = box30312_5_gram6_run0 := by decide +kernel

private theorem box30312_5_gram6_run : box30312_5_gram5_left.bind (run row30312Orientation.signs 7 0xba2121b6b276ba62b162b2617651) = box30312_5_gram6_run0 :=
  box30312_5_gram6_run0_eq

def box30312_5_gram6 : Tree 12 := .close 7 0xba2121b6b276ba62b162b2617651
private theorem box30312_5_gram6_checked : box30312_5_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram6_run (by decide +kernel)

private theorem box30312_5_gram7_run : box30312_5_gram5_right.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram5_right :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram5_right

private def box30312_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram5_right 0 0 5 6 (54240502589180) false).map Grid.toRows)
private def box30312_5_gram7_left : Option (Grid 12) := box30312_5_gram7_leftRows.map Grid.ofRows
private theorem box30312_5_gram7_left_eq : splitChild? row30312Orientation.signs box30312_5_gram5_right 0 0 5 6 (54240502589180) false = box30312_5_gram7_left := by decide +kernel

private def box30312_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram5_right 0 0 5 6 (54240502589180) true).map Grid.toRows)
private def box30312_5_gram7_right : Option (Grid 12) := box30312_5_gram7_rightRows.map Grid.ofRows
private theorem box30312_5_gram7_right_eq : splitChild? row30312Orientation.signs box30312_5_gram5_right 0 0 5 6 (54240502589180) true = box30312_5_gram7_right := by decide +kernel

private def box30312_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_5_gram8_run0 : Option (Grid 12) := box30312_5_gram8_run0Rows.map Grid.ofRows
private theorem box30312_5_gram8_run0_eq : (box30312_5_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_5_gram8_run0 := by decide +kernel

private theorem box30312_5_gram8_run : box30312_5_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_5_gram8_run0 :=
  box30312_5_gram8_run0_eq

def box30312_5_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_5_gram8_checked : box30312_5_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram8_run (by decide +kernel)

private def box30312_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram7_right.bind (run row30312Orientation.signs 32 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6b165716598a46571647174b9b4a6b195649196716471b561975196ba74b9b4a964a9a4989175716598a4a7b196a1a4916571ba619751765191756175b1657165))).map Grid.toRows)
private def box30312_5_gram9_run0 : Option (Grid 12) := box30312_5_gram9_run0Rows.map Grid.ofRows
private theorem box30312_5_gram9_run0_eq : (box30312_5_gram7_right.bind (run row30312Orientation.signs 32 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6b165716598a46571647174b9b4a6b195649196716471b561975196ba74b9b4a964a9a4989175716598a4a7b196a1a4916571ba619751765191756175b1657165)) = box30312_5_gram9_run0 := by decide +kernel

private def box30312_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram9_run0.bind (run row30312Orientation.signs 32 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6))).map Grid.toRows)
private def box30312_5_gram9_run32 : Option (Grid 12) := box30312_5_gram9_run32Rows.map Grid.ofRows
private theorem box30312_5_gram9_run32_eq : (box30312_5_gram9_run0.bind (run row30312Orientation.signs 32 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6)) = box30312_5_gram9_run32 := by decide +kernel

private def box30312_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram9_run32.bind (run row30312Orientation.signs 12 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a975))).map Grid.toRows)
private def box30312_5_gram9_run64 : Option (Grid 12) := box30312_5_gram9_run64Rows.map Grid.ofRows
private theorem box30312_5_gram9_run64_eq : (box30312_5_gram9_run32.bind (run row30312Orientation.signs 12 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a975)) = box30312_5_gram9_run64 := by decide +kernel

private theorem box30312_5_gram9_run : box30312_5_gram7_right.bind (run row30312Orientation.signs 76 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6b165716598a46571647174b9b4a6b195649196716471b561975196ba74b9b4a964a9a4989175716598a4a7b196a1a4916571ba619751765191756175b1657165) = box30312_5_gram9_run64 :=
  run_from_eq row30312Orientation.signs 32 44 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6b165716598a46571647174b9b4a6b195649196716471b561975196ba74b9b4a964a9a4989175716598a4a7b196a1a4916571ba619751765191756175b1657165 box30312_5_gram9_run0_eq (run_from_eq row30312Orientation.signs 32 12 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6 box30312_5_gram9_run32_eq (box30312_5_gram9_run64_eq))

private def box30312_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram9_run64 0 0 5 11 (-87180161419469) false).map Grid.toRows)
private def box30312_5_gram9_left : Option (Grid 12) := box30312_5_gram9_leftRows.map Grid.ofRows
private theorem box30312_5_gram9_left_eq : splitChild? row30312Orientation.signs box30312_5_gram9_run64 0 0 5 11 (-87180161419469) false = box30312_5_gram9_left := by decide +kernel

private def box30312_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram9_run64 0 0 5 11 (-87180161419469) true).map Grid.toRows)
private def box30312_5_gram9_right : Option (Grid 12) := box30312_5_gram9_rightRows.map Grid.ofRows
private theorem box30312_5_gram9_right_eq : splitChild? row30312Orientation.signs box30312_5_gram9_run64 0 0 5 11 (-87180161419469) true = box30312_5_gram9_right := by decide +kernel

private def box30312_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165))).map Grid.toRows)
private def box30312_5_gram10_run0 : Option (Grid 12) := box30312_5_gram10_run0Rows.map Grid.ofRows
private theorem box30312_5_gram10_run0_eq : (box30312_5_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165)) = box30312_5_gram10_run0 := by decide +kernel

private theorem box30312_5_gram10_run : box30312_5_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165) = box30312_5_gram10_run0 :=
  box30312_5_gram10_run0_eq

def box30312_5_gram10 : Tree 12 := .close 3 0x51b991b7b165
private theorem box30312_5_gram10_checked : box30312_5_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box30312_5_gram10_run (by decide +kernel)

private def box30312_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram9_right.bind (run row30312Orientation.signs 17 0xa9b6964196b591757165619465b1647196ba74b9b4a697b596b5b195a975a7b16471))).map Grid.toRows)
private def box30312_5_gram11_run0 : Option (Grid 12) := box30312_5_gram11_run0Rows.map Grid.ofRows
private theorem box30312_5_gram11_run0_eq : (box30312_5_gram9_right.bind (run row30312Orientation.signs 17 0xa9b6964196b591757165619465b1647196ba74b9b4a697b596b5b195a975a7b16471)) = box30312_5_gram11_run0 := by decide +kernel

private theorem box30312_5_gram11_run : box30312_5_gram9_right.bind (run row30312Orientation.signs 17 0xa9b6964196b591757165619465b1647196ba74b9b4a697b596b5b195a975a7b16471) = box30312_5_gram11_run0 :=
  box30312_5_gram11_run0_eq

def box30312_5_gram11 : Tree 12 := .close 17 0xa9b6964196b591757165619465b1647196ba74b9b4a697b596b5b195a975a7b16471
private theorem box30312_5_gram11_checked : box30312_5_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram11_run (by decide +kernel)

def box30312_5_gram9 : Tree 12 := .split 76 0x74b9a498b4a6986476b196a1647174b9a498b4a6b195a97586949864a7b176b16471b56174b9b4a6b195869496a16471b56196ba74b9a498b4a6b195a9756471b56174b9b4a6647174b9b4a665716471ba61975174b9b4a6b165716598a46571647174b9b4a6b195649196716471b561975196ba74b9b4a964a9a4989175716598a4a7b196a1a4916571ba619751765191756175b1657165 5 11 (-87180161419469) box30312_5_gram10 box30312_5_gram11
private theorem box30312_5_gram9_checked : box30312_5_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram9_run box30312_5_gram9_left_eq box30312_5_gram9_right_eq box30312_5_gram10_checked box30312_5_gram11_checked

def box30312_5_gram7 : Tree 12 := .split 0 0x0 5 6 (54240502589180) box30312_5_gram8 box30312_5_gram9
private theorem box30312_5_gram7_checked : box30312_5_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_5_gram7_run box30312_5_gram7_left_eq box30312_5_gram7_right_eq box30312_5_gram8_checked box30312_5_gram9_checked

def box30312_5_gram5 : Tree 12 := .split 1 0xb195 1 6 (-72736307699409) box30312_5_gram6 box30312_5_gram7
private theorem box30312_5_gram5_checked : box30312_5_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram5_run box30312_5_gram5_left_eq box30312_5_gram5_right_eq box30312_5_gram6_checked box30312_5_gram7_checked

private def box30312_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_gram4_right.bind (run row30312Orientation.signs 31 0xba52a2b1b2a1ba2121baa2b621b6b27676b5b2a5a265a1b2b1a265b1a2b176a1b2a1ba21b59797b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175))).map Grid.toRows)
private def box30312_5_gram12_run0 : Option (Grid 12) := box30312_5_gram12_run0Rows.map Grid.ofRows
private theorem box30312_5_gram12_run0_eq : (box30312_5_gram4_right.bind (run row30312Orientation.signs 31 0xba52a2b1b2a1ba2121baa2b621b6b27676b5b2a5a265a1b2b1a265b1a2b176a1b2a1ba21b59797b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175)) = box30312_5_gram12_run0 := by decide +kernel

private theorem box30312_5_gram12_run : box30312_5_gram4_right.bind (run row30312Orientation.signs 31 0xba52a2b1b2a1ba2121baa2b621b6b27676b5b2a5a265a1b2b1a265b1a2b176a1b2a1ba21b59797b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175) = box30312_5_gram12_run0 :=
  box30312_5_gram12_run0_eq

def box30312_5_gram12 : Tree 12 := .close 31 0xba52a2b1b2a1ba2121baa2b621b6b27676b5b2a5a265a1b2b1a265b1a2b176a1b2a1ba21b59797b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175
private theorem box30312_5_gram12_checked : box30312_5_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_5_gram12_run (by decide +kernel)

def box30312_5_gram4 : Tree 12 := .split 4 0xb276b16565717651 5 11 (-65738790323292) box30312_5_gram5 box30312_5_gram12
theorem box30312_5_gram4_checked : box30312_5_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_5_gram4_run box30312_5_gram4_left_eq box30312_5_gram4_right_eq box30312_5_gram5_checked box30312_5_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
