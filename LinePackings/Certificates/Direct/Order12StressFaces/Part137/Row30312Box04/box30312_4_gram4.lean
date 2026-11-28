module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box04.Bounds

/-! # Gram checks for row 30312 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571))).map Grid.toRows)
private def box30312_4_gram4_run0 : Option (Grid 12) := box30312_4_gram4_run0Rows.map Grid.ofRows
private theorem box30312_4_gram4_run0_eq : (box30312_4_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571)) = box30312_4_gram4_run0 := by decide +kernel

private theorem box30312_4_gram4_run : box30312_4_gram3_left.bind (run row30312Orientation.signs 5 0xb276a265b16576a16571) = box30312_4_gram4_run0 :=
  box30312_4_gram4_run0_eq

private def box30312_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram4_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box30312_4_gram4_left : Option (Grid 12) := box30312_4_gram4_leftRows.map Grid.ofRows
private theorem box30312_4_gram4_left_eq : splitChild? row30312Orientation.signs box30312_4_gram4_run0 0 0 5 11 (-64837470614227) false = box30312_4_gram4_left := by decide +kernel

private def box30312_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram4_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box30312_4_gram4_right : Option (Grid 12) := box30312_4_gram4_rightRows.map Grid.ofRows
private theorem box30312_4_gram4_right_eq : splitChild? row30312Orientation.signs box30312_4_gram4_run0 0 0 5 11 (-64837470614227) true = box30312_4_gram4_right := by decide +kernel

private def box30312_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram4_left.bind (run row30312Orientation.signs 2 0x21b6b195))).map Grid.toRows)
private def box30312_4_gram5_run0 : Option (Grid 12) := box30312_4_gram5_run0Rows.map Grid.ofRows
private theorem box30312_4_gram5_run0_eq : (box30312_4_gram4_left.bind (run row30312Orientation.signs 2 0x21b6b195)) = box30312_4_gram5_run0 := by decide +kernel

private theorem box30312_4_gram5_run : box30312_4_gram4_left.bind (run row30312Orientation.signs 2 0x21b6b195) = box30312_4_gram5_run0 :=
  box30312_4_gram5_run0_eq

private def box30312_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram5_run0 0 0 1 6 (-74961960855776) false).map Grid.toRows)
private def box30312_4_gram5_left : Option (Grid 12) := box30312_4_gram5_leftRows.map Grid.ofRows
private theorem box30312_4_gram5_left_eq : splitChild? row30312Orientation.signs box30312_4_gram5_run0 0 0 1 6 (-74961960855776) false = box30312_4_gram5_left := by decide +kernel

private def box30312_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram5_run0 0 0 1 6 (-74961960855776) true).map Grid.toRows)
private def box30312_4_gram5_right : Option (Grid 12) := box30312_4_gram5_rightRows.map Grid.ofRows
private theorem box30312_4_gram5_right_eq : splitChild? row30312Orientation.signs box30312_4_gram5_run0 0 0 1 6 (-74961960855776) true = box30312_4_gram5_right := by decide +kernel

private def box30312_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram5_left.bind (run row30312Orientation.signs 10 0x21baa2b621b6b2a6a265b165ba626571b261a261))).map Grid.toRows)
private def box30312_4_gram6_run0 : Option (Grid 12) := box30312_4_gram6_run0Rows.map Grid.ofRows
private theorem box30312_4_gram6_run0_eq : (box30312_4_gram5_left.bind (run row30312Orientation.signs 10 0x21baa2b621b6b2a6a265b165ba626571b261a261)) = box30312_4_gram6_run0 := by decide +kernel

private theorem box30312_4_gram6_run : box30312_4_gram5_left.bind (run row30312Orientation.signs 10 0x21baa2b621b6b2a6a265b165ba626571b261a261) = box30312_4_gram6_run0 :=
  box30312_4_gram6_run0_eq

def box30312_4_gram6 : Tree 12 := .close 10 0x21baa2b621b6b2a6a265b165ba626571b261a261
private theorem box30312_4_gram6_checked : box30312_4_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram6_run (by decide +kernel)

private theorem box30312_4_gram7_run : box30312_4_gram5_right.bind (run row30312Orientation.signs 0 0x0) = box30312_4_gram5_right :=
  run_from_zero row30312Orientation.signs 0 box30312_4_gram5_right

private def box30312_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram5_right 0 0 5 6 (53344995725886) false).map Grid.toRows)
private def box30312_4_gram7_left : Option (Grid 12) := box30312_4_gram7_leftRows.map Grid.ofRows
private theorem box30312_4_gram7_left_eq : splitChild? row30312Orientation.signs box30312_4_gram5_right 0 0 5 6 (53344995725886) false = box30312_4_gram7_left := by decide +kernel

private def box30312_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram5_right 0 0 5 6 (53344995725886) true).map Grid.toRows)
private def box30312_4_gram7_right : Option (Grid 12) := box30312_4_gram7_rightRows.map Grid.ofRows
private theorem box30312_4_gram7_right_eq : splitChild? row30312Orientation.signs box30312_4_gram5_right 0 0 5 6 (53344995725886) true = box30312_4_gram7_right := by decide +kernel

private def box30312_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_4_gram8_run0 : Option (Grid 12) := box30312_4_gram8_run0Rows.map Grid.ofRows
private theorem box30312_4_gram8_run0_eq : (box30312_4_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_4_gram8_run0 := by decide +kernel

private theorem box30312_4_gram8_run : box30312_4_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_4_gram8_run0 :=
  box30312_4_gram8_run0_eq

def box30312_4_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_4_gram8_checked : box30312_4_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram8_run (by decide +kernel)

private def box30312_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram7_right.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165716598a4a7b1a4916491967165716471b561975196ba74b9b4a964a9a498b195a9759175716598a4a7b196a1a4916571ba61b5619751765191756175b1657165))).map Grid.toRows)
private def box30312_4_gram9_run0 : Option (Grid 12) := box30312_4_gram9_run0Rows.map Grid.ofRows
private theorem box30312_4_gram9_run0_eq : (box30312_4_gram7_right.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165716598a4a7b1a4916491967165716471b561975196ba74b9b4a964a9a498b195a9759175716598a4a7b196a1a4916571ba61b5619751765191756175b1657165)) = box30312_4_gram9_run0 := by decide +kernel

private def box30312_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_run0.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165))).map Grid.toRows)
private def box30312_4_gram9_run32 : Option (Grid 12) := box30312_4_gram9_run32Rows.map Grid.ofRows
private theorem box30312_4_gram9_run32_eq : (box30312_4_gram9_run0.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165)) = box30312_4_gram9_run32 := by decide +kernel

private def box30312_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_run32.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6))).map Grid.toRows)
private def box30312_4_gram9_run64 : Option (Grid 12) := box30312_4_gram9_run64Rows.map Grid.ofRows
private theorem box30312_4_gram9_run64_eq : (box30312_4_gram9_run32.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6)) = box30312_4_gram9_run64 := by decide +kernel

private def box30312_4_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_run64.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a1))).map Grid.toRows)
private def box30312_4_gram9_run96 : Option (Grid 12) := box30312_4_gram9_run96Rows.map Grid.ofRows
private theorem box30312_4_gram9_run96_eq : (box30312_4_gram9_run64.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a1)) = box30312_4_gram9_run96 := by decide +kernel

private def box30312_4_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_run96.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498))).map Grid.toRows)
private def box30312_4_gram9_run128 : Option (Grid 12) := box30312_4_gram9_run128Rows.map Grid.ofRows
private theorem box30312_4_gram9_run128_eq : (box30312_4_gram9_run96.bind (run row30312Orientation.signs 32 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498)) = box30312_4_gram9_run128 := by decide +kernel

private def box30312_4_gram9_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_run128.bind (run row30312Orientation.signs 4 0x96ba74b9b4a6a975))).map Grid.toRows)
private def box30312_4_gram9_run160 : Option (Grid 12) := box30312_4_gram9_run160Rows.map Grid.ofRows
private theorem box30312_4_gram9_run160_eq : (box30312_4_gram9_run128.bind (run row30312Orientation.signs 4 0x96ba74b9b4a6a975)) = box30312_4_gram9_run160 := by decide +kernel

private theorem box30312_4_gram9_run : box30312_4_gram7_right.bind (run row30312Orientation.signs 164 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165716598a4a7b1a4916491967165716471b561975196ba74b9b4a964a9a498b195a9759175716598a4a7b196a1a4916571ba61b5619751765191756175b1657165) = box30312_4_gram9_run160 :=
  run_from_eq row30312Orientation.signs 32 132 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165716598a4a7b1a4916491967165716471b561975196ba74b9b4a964a9a498b195a9759175716598a4a7b196a1a4916571ba61b5619751765191756175b1657165 box30312_4_gram9_run0_eq (run_from_eq row30312Orientation.signs 32 100 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165 box30312_4_gram9_run32_eq (run_from_eq row30312Orientation.signs 32 68 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6 box30312_4_gram9_run64_eq (run_from_eq row30312Orientation.signs 32 36 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a1 box30312_4_gram9_run96_eq (run_from_eq row30312Orientation.signs 32 4 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498 box30312_4_gram9_run128_eq (box30312_4_gram9_run160_eq)))))

private def box30312_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram9_run160 0 0 5 11 (-86048730987654) false).map Grid.toRows)
private def box30312_4_gram9_left : Option (Grid 12) := box30312_4_gram9_leftRows.map Grid.ofRows
private theorem box30312_4_gram9_left_eq : splitChild? row30312Orientation.signs box30312_4_gram9_run160 0 0 5 11 (-86048730987654) false = box30312_4_gram9_left := by decide +kernel

private def box30312_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_4_gram9_run160 0 0 5 11 (-86048730987654) true).map Grid.toRows)
private def box30312_4_gram9_right : Option (Grid 12) := box30312_4_gram9_rightRows.map Grid.ofRows
private theorem box30312_4_gram9_right_eq : splitChild? row30312Orientation.signs box30312_4_gram9_run160 0 0 5 11 (-86048730987654) true = box30312_4_gram9_right := by decide +kernel

private def box30312_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_left.bind (run row30312Orientation.signs 3 0x51b9b195b165))).map Grid.toRows)
private def box30312_4_gram10_run0 : Option (Grid 12) := box30312_4_gram10_run0Rows.map Grid.ofRows
private theorem box30312_4_gram10_run0_eq : (box30312_4_gram9_left.bind (run row30312Orientation.signs 3 0x51b9b195b165)) = box30312_4_gram10_run0 := by decide +kernel

private theorem box30312_4_gram10_run : box30312_4_gram9_left.bind (run row30312Orientation.signs 3 0x51b9b195b165) = box30312_4_gram10_run0 :=
  box30312_4_gram10_run0_eq

def box30312_4_gram10 : Tree 12 := .close 3 0x51b9b195b165
private theorem box30312_4_gram10_checked : box30312_4_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box30312_4_gram10_run (by decide +kernel)

private def box30312_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram9_right.bind (run row30312Orientation.signs 11 0x9461964196ba96b5a9756194916496a16471ba61a761))).map Grid.toRows)
private def box30312_4_gram11_run0 : Option (Grid 12) := box30312_4_gram11_run0Rows.map Grid.ofRows
private theorem box30312_4_gram11_run0_eq : (box30312_4_gram9_right.bind (run row30312Orientation.signs 11 0x9461964196ba96b5a9756194916496a16471ba61a761)) = box30312_4_gram11_run0 := by decide +kernel

private theorem box30312_4_gram11_run : box30312_4_gram9_right.bind (run row30312Orientation.signs 11 0x9461964196ba96b5a9756194916496a16471ba61a761) = box30312_4_gram11_run0 :=
  box30312_4_gram11_run0_eq

def box30312_4_gram11 : Tree 12 := .close 11 0x9461964196ba96b5a9756194916496a16471ba61a761
private theorem box30312_4_gram11_checked : box30312_4_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram11_run (by decide +kernel)

def box30312_4_gram9 : Tree 12 := .split 164 0x96ba74b9b4a6a97571656194916476b196a165716471ba61a761976196ba74b9a498b4a6b195a9759175b165716561949864a7b176b196a165716471ba619761b56196ba74b9a498b4a6b195a9759175b165716598a486946194a7b176b196a16571a4716471ba61b5617461975196ba74b9a498b4a6b195a9759175716598a46194a7b176b196a16571a4716471ba61b561746174b9a498b4a6b195a97561949864a7b176b196a16471b56196ba74b9b4a6b195a9758694a7b176b16471b561975196ba74b9b4a6b19591756471ba61b56174b9b4a6b19576b16471b561975174b9a498b4a6b195b165716598a476b1a49165716471b561975174b9a498b4a6b195a9759175b165716598a4a7b1a4916491967165716471b561975196ba74b9b4a964a9a498b195a9759175716598a4a7b196a1a4916571ba61b5619751765191756175b1657165 5 11 (-86048730987654) box30312_4_gram10 box30312_4_gram11
private theorem box30312_4_gram9_checked : box30312_4_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram9_run box30312_4_gram9_left_eq box30312_4_gram9_right_eq box30312_4_gram10_checked box30312_4_gram11_checked

def box30312_4_gram7 : Tree 12 := .split 0 0x0 5 6 (53344995725886) box30312_4_gram8 box30312_4_gram9
private theorem box30312_4_gram7_checked : box30312_4_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_4_gram7_run box30312_4_gram7_left_eq box30312_4_gram7_right_eq box30312_4_gram8_checked box30312_4_gram9_checked

def box30312_4_gram5 : Tree 12 := .split 2 0x21b6b195 1 6 (-74961960855776) box30312_4_gram6 box30312_4_gram7
private theorem box30312_4_gram5_checked : box30312_4_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram5_run box30312_4_gram5_left_eq box30312_4_gram5_right_eq box30312_4_gram6_checked box30312_4_gram7_checked

private def box30312_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_4_gram4_right.bind (run row30312Orientation.signs 21 0x21bab2a6a2b5a1b5b2a5a2b1ba21b59797b5a1b5a1b2b1a2ba62b162b2a1ba71b597b29721b697b5b175))).map Grid.toRows)
private def box30312_4_gram12_run0 : Option (Grid 12) := box30312_4_gram12_run0Rows.map Grid.ofRows
private theorem box30312_4_gram12_run0_eq : (box30312_4_gram4_right.bind (run row30312Orientation.signs 21 0x21bab2a6a2b5a1b5b2a5a2b1ba21b59797b5a1b5a1b2b1a2ba62b162b2a1ba71b597b29721b697b5b175)) = box30312_4_gram12_run0 := by decide +kernel

private theorem box30312_4_gram12_run : box30312_4_gram4_right.bind (run row30312Orientation.signs 21 0x21bab2a6a2b5a1b5b2a5a2b1ba21b59797b5a1b5a1b2b1a2ba62b162b2a1ba71b597b29721b697b5b175) = box30312_4_gram12_run0 :=
  box30312_4_gram12_run0_eq

def box30312_4_gram12 : Tree 12 := .close 21 0x21bab2a6a2b5a1b5b2a5a2b1ba21b59797b5a1b5a1b2b1a2ba62b162b2a1ba71b597b29721b697b5b175
private theorem box30312_4_gram12_checked : box30312_4_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_4_gram12_run (by decide +kernel)

def box30312_4_gram4 : Tree 12 := .split 5 0xb276a265b16576a16571 5 11 (-64837470614227) box30312_4_gram5 box30312_4_gram12
theorem box30312_4_gram4_checked : box30312_4_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_4_gram4_run box30312_4_gram4_left_eq box30312_4_gram4_right_eq box30312_4_gram5_checked box30312_4_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
