module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.Bounds

/-! # Gram checks for row 30312 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571))).map Grid.toRows)
private def box30312_6_gram4_run0 : Option (Grid 12) := box30312_6_gram4_run0Rows.map Grid.ofRows
private theorem box30312_6_gram4_run0_eq : (box30312_6_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571)) = box30312_6_gram4_run0 := by decide +kernel

private theorem box30312_6_gram4_run : box30312_6_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571) = box30312_6_gram4_run0 :=
  box30312_6_gram4_run0_eq

private def box30312_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram4_run0 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box30312_6_gram4_left : Option (Grid 12) := box30312_6_gram4_leftRows.map Grid.ofRows
private theorem box30312_6_gram4_left_eq : splitChild? row30312Orientation.signs box30312_6_gram4_run0 0 0 5 11 (-66641564686245) false = box30312_6_gram4_left := by decide +kernel

private def box30312_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram4_run0 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box30312_6_gram4_right : Option (Grid 12) := box30312_6_gram4_rightRows.map Grid.ofRows
private theorem box30312_6_gram4_right_eq : splitChild? row30312Orientation.signs box30312_6_gram4_run0 0 0 5 11 (-66641564686245) true = box30312_6_gram4_right := by decide +kernel

private def box30312_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram4_left.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_6_gram5_run0 : Option (Grid 12) := box30312_6_gram5_run0Rows.map Grid.ofRows
private theorem box30312_6_gram5_run0_eq : (box30312_6_gram4_left.bind (run row30312Orientation.signs 1 0xb195)) = box30312_6_gram5_run0 := by decide +kernel

private theorem box30312_6_gram5_run : box30312_6_gram4_left.bind (run row30312Orientation.signs 1 0xb195) = box30312_6_gram5_run0 :=
  box30312_6_gram5_run0_eq

private def box30312_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram5_run0 0 0 1 6 (-70487010349082) false).map Grid.toRows)
private def box30312_6_gram5_left : Option (Grid 12) := box30312_6_gram5_leftRows.map Grid.ofRows
private theorem box30312_6_gram5_left_eq : splitChild? row30312Orientation.signs box30312_6_gram5_run0 0 0 1 6 (-70487010349082) false = box30312_6_gram5_left := by decide +kernel

private def box30312_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram5_run0 0 0 1 6 (-70487010349082) true).map Grid.toRows)
private def box30312_6_gram5_right : Option (Grid 12) := box30312_6_gram5_rightRows.map Grid.ofRows
private theorem box30312_6_gram5_right_eq : splitChild? row30312Orientation.signs box30312_6_gram5_run0 0 0 1 6 (-70487010349082) true = box30312_6_gram5_right := by decide +kernel

private def box30312_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram5_left.bind (run row30312Orientation.signs 9 0xba2121b6b2a6a265b165ba626571b261a261))).map Grid.toRows)
private def box30312_6_gram6_run0 : Option (Grid 12) := box30312_6_gram6_run0Rows.map Grid.ofRows
private theorem box30312_6_gram6_run0_eq : (box30312_6_gram5_left.bind (run row30312Orientation.signs 9 0xba2121b6b2a6a265b165ba626571b261a261)) = box30312_6_gram6_run0 := by decide +kernel

private theorem box30312_6_gram6_run : box30312_6_gram5_left.bind (run row30312Orientation.signs 9 0xba2121b6b2a6a265b165ba626571b261a261) = box30312_6_gram6_run0 :=
  box30312_6_gram6_run0_eq

def box30312_6_gram6 : Tree 12 := .close 9 0xba2121b6b2a6a265b165ba626571b261a261
private theorem box30312_6_gram6_checked : box30312_6_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram6_run (by decide +kernel)

private def box30312_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram5_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_6_gram7_run0 : Option (Grid 12) := box30312_6_gram7_run0Rows.map Grid.ofRows
private theorem box30312_6_gram7_run0_eq : (box30312_6_gram5_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_6_gram7_run0 := by decide +kernel

private theorem box30312_6_gram7_run : box30312_6_gram5_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_6_gram7_run0 :=
  box30312_6_gram7_run0_eq

private def box30312_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram7_run0 0 0 5 6 (55136625539830) false).map Grid.toRows)
private def box30312_6_gram7_left : Option (Grid 12) := box30312_6_gram7_leftRows.map Grid.ofRows
private theorem box30312_6_gram7_left_eq : splitChild? row30312Orientation.signs box30312_6_gram7_run0 0 0 5 6 (55136625539830) false = box30312_6_gram7_left := by decide +kernel

private def box30312_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram7_run0 0 0 5 6 (55136625539830) true).map Grid.toRows)
private def box30312_6_gram7_right : Option (Grid 12) := box30312_6_gram7_rightRows.map Grid.ofRows
private theorem box30312_6_gram7_right_eq : splitChild? row30312Orientation.signs box30312_6_gram7_run0 0 0 5 6 (55136625539830) true = box30312_6_gram7_right := by decide +kernel

private def box30312_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_6_gram8_run0 : Option (Grid 12) := box30312_6_gram8_run0Rows.map Grid.ofRows
private theorem box30312_6_gram8_run0_eq : (box30312_6_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_6_gram8_run0 := by decide +kernel

private theorem box30312_6_gram8_run : box30312_6_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_6_gram8_run0 :=
  box30312_6_gram8_run0_eq

def box30312_6_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_6_gram8_checked : box30312_6_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram8_run (by decide +kernel)

private def box30312_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram7_right.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1a4916491967165716471b561975196ba74b964a9a498b195a9759175b165716598a4a05296a1a4916571ba61a761b56150619751765191756175a265b1657165))).map Grid.toRows)
private def box30312_6_gram9_run0 : Option (Grid 12) := box30312_6_gram9_run0Rows.map Grid.ofRows
private theorem box30312_6_gram9_run0_eq : (box30312_6_gram7_right.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1a4916491967165716471b561975196ba74b964a9a498b195a9759175b165716598a4a05296a1a4916571ba61a761b56150619751765191756175a265b1657165)) = box30312_6_gram9_run0 := by decide +kernel

private def box30312_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_run0.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1))).map Grid.toRows)
private def box30312_6_gram9_run32 : Option (Grid 12) := box30312_6_gram9_run32Rows.map Grid.ofRows
private theorem box30312_6_gram9_run32_eq : (box30312_6_gram9_run0.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1)) = box30312_6_gram9_run32 := by decide +kernel

private def box30312_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_run32.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471))).map Grid.toRows)
private def box30312_6_gram9_run64 : Option (Grid 12) := box30312_6_gram9_run64Rows.map Grid.ofRows
private theorem box30312_6_gram9_run64_eq : (box30312_6_gram9_run32.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471)) = box30312_6_gram9_run64 := by decide +kernel

private def box30312_6_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_run64.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b1))).map Grid.toRows)
private def box30312_6_gram9_run96 : Option (Grid 12) := box30312_6_gram9_run96Rows.map Grid.ofRows
private theorem box30312_6_gram9_run96_eq : (box30312_6_gram9_run64.bind (run row30312Orientation.signs 32 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b1)) = box30312_6_gram9_run96 := by decide +kernel

private def box30312_6_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_run96.bind (run row30312Orientation.signs 31 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6))).map Grid.toRows)
private def box30312_6_gram9_run128 : Option (Grid 12) := box30312_6_gram9_run128Rows.map Grid.ofRows
private theorem box30312_6_gram9_run128_eq : (box30312_6_gram9_run96.bind (run row30312Orientation.signs 31 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6)) = box30312_6_gram9_run128 := by decide +kernel

private theorem box30312_6_gram9_run : box30312_6_gram7_right.bind (run row30312Orientation.signs 159 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1a4916491967165716471b561975196ba74b964a9a498b195a9759175b165716598a4a05296a1a4916571ba61a761b56150619751765191756175a265b1657165) = box30312_6_gram9_run128 :=
  run_from_eq row30312Orientation.signs 32 127 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1a4916491967165716471b561975196ba74b964a9a498b195a9759175b165716598a4a05296a1a4916571ba61a761b56150619751765191756175a265b1657165 box30312_6_gram9_run0_eq (run_from_eq row30312Orientation.signs 32 95 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1 box30312_6_gram9_run32_eq (run_from_eq row30312Orientation.signs 32 63 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471 box30312_6_gram9_run64_eq (run_from_eq row30312Orientation.signs 32 31 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b1 box30312_6_gram9_run96_eq (box30312_6_gram9_run128_eq))))

private def box30312_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram9_run128 0 0 5 11 (-87756941756210) false).map Grid.toRows)
private def box30312_6_gram9_left : Option (Grid 12) := box30312_6_gram9_leftRows.map Grid.ofRows
private theorem box30312_6_gram9_left_eq : splitChild? row30312Orientation.signs box30312_6_gram9_run128 0 0 5 11 (-87756941756210) false = box30312_6_gram9_left := by decide +kernel

private def box30312_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram9_run128 0 0 5 11 (-87756941756210) true).map Grid.toRows)
private def box30312_6_gram9_right : Option (Grid 12) := box30312_6_gram9_rightRows.map Grid.ofRows
private theorem box30312_6_gram9_right_eq : splitChild? row30312Orientation.signs box30312_6_gram9_run128 0 0 5 11 (-87756941756210) true = box30312_6_gram9_right := by decide +kernel

private def box30312_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165))).map Grid.toRows)
private def box30312_6_gram10_run0 : Option (Grid 12) := box30312_6_gram10_run0Rows.map Grid.ofRows
private theorem box30312_6_gram10_run0_eq : (box30312_6_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165)) = box30312_6_gram10_run0 := by decide +kernel

private theorem box30312_6_gram10_run : box30312_6_gram9_left.bind (run row30312Orientation.signs 3 0x51b991b7b165) = box30312_6_gram10_run0 :=
  box30312_6_gram10_run0_eq

def box30312_6_gram10 : Tree 12 := .close 3 0x51b991b7b165
private theorem box30312_6_gram10_checked : box30312_6_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram10_run (by decide +kernel)

private def box30312_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram9_right.bind (run row30312Orientation.signs 32 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b1657165869461949864637276b165b16471b271ba61329096ba74b9a49893b721b6b4a6a7b597b596b5a1b572a5b195a97586949864b372a7b176b196a190a16471))).map Grid.toRows)
private def box30312_6_gram11_run0 : Option (Grid 12) := box30312_6_gram11_run0Rows.map Grid.ofRows
private theorem box30312_6_gram11_run0_eq : (box30312_6_gram9_right.bind (run row30312Orientation.signs 32 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b1657165869461949864637276b165b16471b271ba61329096ba74b9a49893b721b6b4a6a7b597b596b5a1b572a5b195a97586949864b372a7b176b196a190a16471)) = box30312_6_gram11_run0 := by decide +kernel

private def box30312_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram11_run0.bind (run row30312Orientation.signs 32 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b165))).map Grid.toRows)
private def box30312_6_gram11_run32 : Option (Grid 12) := box30312_6_gram11_run32Rows.map Grid.ofRows
private theorem box30312_6_gram11_run32_eq : (box30312_6_gram11_run0.bind (run row30312Orientation.signs 32 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b165)) = box30312_6_gram11_run32 := by decide +kernel

private def box30312_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram11_run32.bind (run row30312Orientation.signs 20 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175))).map Grid.toRows)
private def box30312_6_gram11_run64 : Option (Grid 12) := box30312_6_gram11_run64Rows.map Grid.ofRows
private theorem box30312_6_gram11_run64_eq : (box30312_6_gram11_run32.bind (run row30312Orientation.signs 20 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175)) = box30312_6_gram11_run64 := by decide +kernel

private theorem box30312_6_gram11_run : box30312_6_gram9_right.bind (run row30312Orientation.signs 84 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b1657165869461949864637276b165b16471b271ba61329096ba74b9a49893b721b6b4a6a7b597b596b5a1b572a5b195a97586949864b372a7b176b196a190a16471) = box30312_6_gram11_run64 :=
  run_from_eq row30312Orientation.signs 32 52 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b1657165869461949864637276b165b16471b271ba61329096ba74b9a49893b721b6b4a6a7b597b596b5a1b572a5b195a97586949864b372a7b176b196a190a16471 box30312_6_gram11_run0_eq (run_from_eq row30312Orientation.signs 32 20 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b165 box30312_6_gram11_run32_eq (box30312_6_gram11_run64_eq))

def box30312_6_gram11 : Tree 12 := .close 84 0x8743438243728742873282b14271b8617461321074b982a943a842b621b6b4a6b2763176a4752175a2657165b894819461949864a392637276b165b1b4716471b27174617451321096ba74b954b9b8a9a49821b6b4a682a6b276317696b572a5a9752175b265b1657165869461949864637276b165b16471b271ba61329096ba74b9a49893b721b6b4a6a7b597b596b5a1b572a5b195a97586949864b372a7b176b196a190a16471
private theorem box30312_6_gram11_checked : box30312_6_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram11_run (by decide +kernel)

def box30312_6_gram9 : Tree 12 := .split 159 0x74b9b2a9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b16471b56174b9a498b4a6b1958694986496a190a16471b56196ba74b9a498b4a6b195a97586949864a092a7b176b196a190a16471b56196ba74b9a498b4a6b195a97598a48694a092a7b176b190a1a4916471b561975196ba74b9a498b4a6b195a9759175a265716598a4a7b176b165716471ba61b561975174b9a498b4a6b1959175b165716598a46471b56174b9a498b4a6b19576b1a49165716471b561975174b9b4a6b195a975b165716598a465716471a761b5619751327074b9a498b4a6b1959175716598a476b1a4916491967165716471b561975196ba74b964a9a498b195a9759175b165716598a4a05296a1a4916571ba61a761b56150619751765191756175a265b1657165 5 11 (-87756941756210) box30312_6_gram10 box30312_6_gram11
private theorem box30312_6_gram9_checked : box30312_6_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram9_run box30312_6_gram9_left_eq box30312_6_gram9_right_eq box30312_6_gram10_checked box30312_6_gram11_checked

def box30312_6_gram7 : Tree 12 := .split 1 0x6571 5 6 (55136625539830) box30312_6_gram8 box30312_6_gram9
private theorem box30312_6_gram7_checked : box30312_6_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram7_run box30312_6_gram7_left_eq box30312_6_gram7_right_eq box30312_6_gram8_checked box30312_6_gram9_checked

def box30312_6_gram5 : Tree 12 := .split 1 0xb195 1 6 (-70487010349082) box30312_6_gram6 box30312_6_gram7
private theorem box30312_6_gram5_checked : box30312_6_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram5_run box30312_6_gram5_left_eq box30312_6_gram5_right_eq box30312_6_gram6_checked box30312_6_gram7_checked

private def box30312_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a2b1b2a1ba2121ba21b6b27676b5a1b5b1a265b1a2b176a1b2a1ba21b59721b697b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175))).map Grid.toRows)
private def box30312_6_gram12_run0 : Option (Grid 12) := box30312_6_gram12_run0Rows.map Grid.ofRows
private theorem box30312_6_gram12_run0_eq : (box30312_6_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a2b1b2a1ba2121ba21b6b27676b5a1b5b1a265b1a2b176a1b2a1ba21b59721b697b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175)) = box30312_6_gram12_run0 := by decide +kernel

private theorem box30312_6_gram12_run : box30312_6_gram4_right.bind (run row30312Orientation.signs 29 0xa2b5a2b1b2a1ba2121ba21b6b27676b5a1b5b1a265b1a2b176a1b2a1ba21b59721b697b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175) = box30312_6_gram12_run0 :=
  box30312_6_gram12_run0_eq

def box30312_6_gram12 : Tree 12 := .close 29 0xa2b5a2b1b2a1ba2121ba21b6b27676b5a1b5b1a265b1a2b176a1b2a1ba21b59721b697b5a1b561b5b1a5ba75a1b2ba71b597b29721b697b5b175
private theorem box30312_6_gram12_checked : box30312_6_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram12_run (by decide +kernel)

def box30312_6_gram4 : Tree 12 := .split 5 0xb276a265b16576a16571 5 11 (-66641564686245) box30312_6_gram5 box30312_6_gram12
theorem box30312_6_gram4_checked : box30312_6_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram4_run box30312_6_gram4_left_eq box30312_6_gram4_right_eq box30312_6_gram5_checked box30312_6_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
