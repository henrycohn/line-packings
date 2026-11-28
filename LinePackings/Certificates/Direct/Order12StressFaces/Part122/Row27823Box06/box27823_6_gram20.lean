module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box06.Bounds

/-! # Gram checks for row 27823 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram0_right.bind (run row27823Orientation.signs 3 0x63b898b3b093))).map Grid.toRows)
private def box27823_6_gram20_run0 : Option (Grid 12) := box27823_6_gram20_run0Rows.map Grid.ofRows
private theorem box27823_6_gram20_run0_eq : (box27823_6_gram0_right.bind (run row27823Orientation.signs 3 0x63b898b3b093)) = box27823_6_gram20_run0 := by decide +kernel

private theorem box27823_6_gram20_run : box27823_6_gram0_right.bind (run row27823Orientation.signs 3 0x63b898b3b093) = box27823_6_gram20_run0 :=
  box27823_6_gram20_run0_eq

private def box27823_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram20_run0 0 0 1 11 (104643772680432) false).map Grid.toRows)
private def box27823_6_gram20_left : Option (Grid 12) := box27823_6_gram20_leftRows.map Grid.ofRows
private theorem box27823_6_gram20_left_eq : splitChild? row27823Orientation.signs box27823_6_gram20_run0 0 0 1 11 (104643772680432) false = box27823_6_gram20_left := by decide +kernel

private def box27823_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram20_run0 0 0 1 11 (104643772680432) true).map Grid.toRows)
private def box27823_6_gram20_right : Option (Grid 12) := box27823_6_gram20_rightRows.map Grid.ofRows
private theorem box27823_6_gram20_right_eq : splitChild? row27823Orientation.signs box27823_6_gram20_run0 0 0 1 11 (104643772680432) true = box27823_6_gram20_right := by decide +kernel

private theorem box27823_6_gram21_run : box27823_6_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_6_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_6_gram20_left

private def box27823_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram20_left 0 0 3 11 (-60012309830377) false).map Grid.toRows)
private def box27823_6_gram21_left : Option (Grid 12) := box27823_6_gram21_leftRows.map Grid.ofRows
private theorem box27823_6_gram21_left_eq : splitChild? row27823Orientation.signs box27823_6_gram20_left 0 0 3 11 (-60012309830377) false = box27823_6_gram21_left := by decide +kernel

private def box27823_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram20_left 0 0 3 11 (-60012309830377) true).map Grid.toRows)
private def box27823_6_gram21_right : Option (Grid 12) := box27823_6_gram21_rightRows.map Grid.ofRows
private theorem box27823_6_gram21_right_eq : splitChild? row27823Orientation.signs box27823_6_gram20_left 0 0 3 11 (-60012309830377) true = box27823_6_gram21_right := by decide +kernel

private theorem box27823_6_gram22_run : box27823_6_gram21_left.bind (run row27823Orientation.signs 0 0x0) = box27823_6_gram21_left :=
  run_from_zero row27823Orientation.signs 0 box27823_6_gram21_left

private def box27823_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram21_left 0 0 1 11 (66665608684635) false).map Grid.toRows)
private def box27823_6_gram22_left : Option (Grid 12) := box27823_6_gram22_leftRows.map Grid.ofRows
private theorem box27823_6_gram22_left_eq : splitChild? row27823Orientation.signs box27823_6_gram21_left 0 0 1 11 (66665608684635) false = box27823_6_gram22_left := by decide +kernel

private def box27823_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram21_left 0 0 1 11 (66665608684635) true).map Grid.toRows)
private def box27823_6_gram22_right : Option (Grid 12) := box27823_6_gram22_rightRows.map Grid.ofRows
private theorem box27823_6_gram22_right_eq : splitChild? row27823Orientation.signs box27823_6_gram21_left 0 0 1 11 (66665608684635) true = box27823_6_gram22_right := by decide +kernel

private def box27823_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram22_left.bind (run row27823Orientation.signs 32 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130321032b1b251b23121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121b0b251b051b031))).map Grid.toRows)
private def box27823_6_gram23_run0 : Option (Grid 12) := box27823_6_gram23_run0Rows.map Grid.ofRows
private theorem box27823_6_gram23_run0_eq : (box27823_6_gram22_left.bind (run row27823Orientation.signs 32 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130321032b1b251b23121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121b0b251b051b031)) = box27823_6_gram23_run0 := by decide +kernel

private def box27823_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram23_run0.bind (run row27823Orientation.signs 32 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130))).map Grid.toRows)
private def box27823_6_gram23_run32 : Option (Grid 12) := box27823_6_gram23_run32Rows.map Grid.ofRows
private theorem box27823_6_gram23_run32_eq : (box27823_6_gram23_run0.bind (run row27823Orientation.signs 32 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130)) = box27823_6_gram23_run32 := by decide +kernel

private def box27823_6_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram23_run32.bind (run row27823Orientation.signs 1 0xb152))).map Grid.toRows)
private def box27823_6_gram23_run64 : Option (Grid 12) := box27823_6_gram23_run64Rows.map Grid.ofRows
private theorem box27823_6_gram23_run64_eq : (box27823_6_gram23_run32.bind (run row27823Orientation.signs 1 0xb152)) = box27823_6_gram23_run64 := by decide +kernel

private theorem box27823_6_gram23_run : box27823_6_gram22_left.bind (run row27823Orientation.signs 65 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130321032b1b251b23121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121b0b251b051b031) = box27823_6_gram23_run64 :=
  run_from_eq row27823Orientation.signs 32 33 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130321032b1b251b23121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121b0b251b051b031 box27823_6_gram23_run0_eq (run_from_eq row27823Orientation.signs 32 1 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130 box27823_6_gram23_run32_eq (box27823_6_gram23_run64_eq))

private def box27823_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram23_run64 0 0 3 11 (-79986410702577) false).map Grid.toRows)
private def box27823_6_gram23_left : Option (Grid 12) := box27823_6_gram23_leftRows.map Grid.ofRows
private theorem box27823_6_gram23_left_eq : splitChild? row27823Orientation.signs box27823_6_gram23_run64 0 0 3 11 (-79986410702577) false = box27823_6_gram23_left := by decide +kernel

private def box27823_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram23_run64 0 0 3 11 (-79986410702577) true).map Grid.toRows)
private def box27823_6_gram23_right : Option (Grid 12) := box27823_6_gram23_rightRows.map Grid.ofRows
private theorem box27823_6_gram23_right_eq : splitChild? row27823Orientation.signs box27823_6_gram23_run64 0 0 3 11 (-79986410702577) true = box27823_6_gram23_right := by decide +kernel

private def box27823_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram23_left.bind (run row27823Orientation.signs 4 0x9683632091b898b3))).map Grid.toRows)
private def box27823_6_gram24_run0 : Option (Grid 12) := box27823_6_gram24_run0Rows.map Grid.ofRows
private theorem box27823_6_gram24_run0_eq : (box27823_6_gram23_left.bind (run row27823Orientation.signs 4 0x9683632091b898b3)) = box27823_6_gram24_run0 := by decide +kernel

private theorem box27823_6_gram24_run : box27823_6_gram23_left.bind (run row27823Orientation.signs 4 0x9683632091b898b3) = box27823_6_gram24_run0 :=
  box27823_6_gram24_run0_eq

private def box27823_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram24_run0 0 0 1 11 (48596802697082) false).map Grid.toRows)
private def box27823_6_gram24_left : Option (Grid 12) := box27823_6_gram24_leftRows.map Grid.ofRows
private theorem box27823_6_gram24_left_eq : splitChild? row27823Orientation.signs box27823_6_gram24_run0 0 0 1 11 (48596802697082) false = box27823_6_gram24_left := by decide +kernel

private def box27823_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram24_run0 0 0 1 11 (48596802697082) true).map Grid.toRows)
private def box27823_6_gram24_right : Option (Grid 12) := box27823_6_gram24_rightRows.map Grid.ofRows
private theorem box27823_6_gram24_right_eq : splitChild? row27823Orientation.signs box27823_6_gram24_run0 0 0 1 11 (48596802697082) true = box27823_6_gram24_right := by decide +kernel

private def box27823_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_6_gram25_run0 : Option (Grid 12) := box27823_6_gram25_run0Rows.map Grid.ofRows
private theorem box27823_6_gram25_run0_eq : (box27823_6_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_6_gram25_run0 := by decide +kernel

private theorem box27823_6_gram25_run : box27823_6_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_6_gram25_run0 :=
  box27823_6_gram25_run0_eq

def box27823_6_gram25 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_6_gram25_checked : box27823_6_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram25_run (by decide +kernel)

private def box27823_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram24_right.bind (run row27823Orientation.signs 32 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b25121b063205310321063b9965365b232b1b251b0519231502121b063205310b21063b991b3965365b2605253b132b150b1b051b231b031))).map Grid.toRows)
private def box27823_6_gram26_run0 : Option (Grid 12) := box27823_6_gram26_run0Rows.map Grid.ofRows
private theorem box27823_6_gram26_run0_eq : (box27823_6_gram24_right.bind (run row27823Orientation.signs 32 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b25121b063205310321063b9965365b232b1b251b0519231502121b063205310b21063b991b3965365b2605253b132b150b1b051b231b031)) = box27823_6_gram26_run0 := by decide +kernel

private def box27823_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram26_run0.bind (run row27823Orientation.signs 31 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b9))).map Grid.toRows)
private def box27823_6_gram26_run32 : Option (Grid 12) := box27823_6_gram26_run32Rows.map Grid.ofRows
private theorem box27823_6_gram26_run32_eq : (box27823_6_gram26_run0.bind (run row27823Orientation.signs 31 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b9)) = box27823_6_gram26_run32 := by decide +kernel

private theorem box27823_6_gram26_run : box27823_6_gram24_right.bind (run row27823Orientation.signs 63 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b25121b063205310321063b9965365b232b1b251b0519231502121b063205310b21063b991b3965365b2605253b132b150b1b051b231b031) = box27823_6_gram26_run32 :=
  run_from_eq row27823Orientation.signs 32 31 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b25121b063205310321063b9965365b232b1b251b0519231502121b063205310b21063b991b3965365b2605253b132b150b1b051b231b031 box27823_6_gram26_run0_eq (box27823_6_gram26_run32_eq)

def box27823_6_gram26 : Tree 12 := .close 63 0x21b6613221306320321063b932b992b661b39683605365b2b2519231502161b021306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b25121b063205310321063b9965365b232b1b251b0519231502121b063205310b21063b991b3965365b2605253b132b150b1b051b231b031
private theorem box27823_6_gram26_checked : box27823_6_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram26_run (by decide +kernel)

def box27823_6_gram24 : Tree 12 := .split 4 0x9683632091b898b3 1 11 (48596802697082) box27823_6_gram25 box27823_6_gram26
private theorem box27823_6_gram24_checked : box27823_6_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram24_run box27823_6_gram24_left_eq box27823_6_gram24_right_eq box27823_6_gram25_checked box27823_6_gram26_checked

private def box27823_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram23_right.bind (run row27823Orientation.signs 32 0xb062603232b1b251b051b23160316321502161b021306320321032b963b861b892b692b381b321b396539253605365b260b2b15252b132b150b1b251b051b231b03150212130632053103210))).map Grid.toRows)
private def box27823_6_gram27_run0 : Option (Grid 12) := box27823_6_gram27_run0Rows.map Grid.ofRows
private theorem box27823_6_gram27_run0_eq : (box27823_6_gram23_right.bind (run row27823Orientation.signs 32 0xb062603232b1b251b051b23160316321502161b021306320321032b963b861b892b692b381b321b396539253605365b260b2b15252b132b150b1b251b051b231b03150212130632053103210)) = box27823_6_gram27_run0 := by decide +kernel

private def box27823_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram27_run0.bind (run row27823Orientation.signs 6 0xb062603232b1b251b051b231))).map Grid.toRows)
private def box27823_6_gram27_run32 : Option (Grid 12) := box27823_6_gram27_run32Rows.map Grid.ofRows
private theorem box27823_6_gram27_run32_eq : (box27823_6_gram27_run0.bind (run row27823Orientation.signs 6 0xb062603232b1b251b051b231)) = box27823_6_gram27_run32 := by decide +kernel

private theorem box27823_6_gram27_run : box27823_6_gram23_right.bind (run row27823Orientation.signs 38 0xb062603232b1b251b051b23160316321502161b021306320321032b963b861b892b692b381b321b396539253605365b260b2b15252b132b150b1b251b051b231b03150212130632053103210) = box27823_6_gram27_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0xb062603232b1b251b051b23160316321502161b021306320321032b963b861b892b692b381b321b396539253605365b260b2b15252b132b150b1b251b051b231b03150212130632053103210 box27823_6_gram27_run0_eq (box27823_6_gram27_run32_eq)

def box27823_6_gram27 : Tree 12 := .close 38 0xb062603232b1b251b051b23160316321502161b021306320321032b963b861b892b692b381b321b396539253605365b260b2b15252b132b150b1b251b051b231b03150212130632053103210
private theorem box27823_6_gram27_checked : box27823_6_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram27_run (by decide +kernel)

def box27823_6_gram23 : Tree 12 := .split 65 0xb152605232b150b1b251b231b031502121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b23121303210b15232b1b251b2312130321032b1b251b23121303210b15232b1b251b2312130321032b1b2512130321032b1b2512130321032b1b25121b0b251b051b031 3 11 (-79986410702577) box27823_6_gram24 box27823_6_gram27
private theorem box27823_6_gram23_checked : box27823_6_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram23_run box27823_6_gram23_left_eq box27823_6_gram23_right_eq box27823_6_gram24_checked box27823_6_gram27_checked

private def box27823_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_6_gram28_run0 : Option (Grid 12) := box27823_6_gram28_run0Rows.map Grid.ofRows
private theorem box27823_6_gram28_run0_eq : (box27823_6_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_6_gram28_run0 := by decide +kernel

private theorem box27823_6_gram28_run : box27823_6_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_6_gram28_run0 :=
  box27823_6_gram28_run0_eq

private def box27823_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram28_run0 0 0 3 11 (-79986410702577) false).map Grid.toRows)
private def box27823_6_gram28_left : Option (Grid 12) := box27823_6_gram28_leftRows.map Grid.ofRows
private theorem box27823_6_gram28_left_eq : splitChild? row27823Orientation.signs box27823_6_gram28_run0 0 0 3 11 (-79986410702577) false = box27823_6_gram28_left := by decide +kernel

private def box27823_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram28_run0 0 0 3 11 (-79986410702577) true).map Grid.toRows)
private def box27823_6_gram28_right : Option (Grid 12) := box27823_6_gram28_rightRows.map Grid.ofRows
private theorem box27823_6_gram28_right_eq : splitChild? row27823Orientation.signs box27823_6_gram28_run0 0 0 3 11 (-79986410702577) true = box27823_6_gram28_right := by decide +kernel

private def box27823_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram28_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_6_gram29_run0 : Option (Grid 12) := box27823_6_gram29_run0Rows.map Grid.ofRows
private theorem box27823_6_gram29_run0_eq : (box27823_6_gram28_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_6_gram29_run0 := by decide +kernel

private theorem box27823_6_gram29_run : box27823_6_gram28_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_6_gram29_run0 :=
  box27823_6_gram29_run0_eq

private def box27823_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram29_run0 0 0 1 11 (85654690682533) false).map Grid.toRows)
private def box27823_6_gram29_left : Option (Grid 12) := box27823_6_gram29_leftRows.map Grid.ofRows
private theorem box27823_6_gram29_left_eq : splitChild? row27823Orientation.signs box27823_6_gram29_run0 0 0 1 11 (85654690682533) false = box27823_6_gram29_left := by decide +kernel

private def box27823_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram29_run0 0 0 1 11 (85654690682533) true).map Grid.toRows)
private def box27823_6_gram29_right : Option (Grid 12) := box27823_6_gram29_rightRows.map Grid.ofRows
private theorem box27823_6_gram29_right_eq : splitChild? row27823Orientation.signs box27823_6_gram29_run0 0 0 1 11 (85654690682533) true = box27823_6_gram29_right := by decide +kernel

private def box27823_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27823_6_gram30_run0 : Option (Grid 12) := box27823_6_gram30_run0Rows.map Grid.ofRows
private theorem box27823_6_gram30_run0_eq : (box27823_6_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3)) = box27823_6_gram30_run0 := by decide +kernel

private theorem box27823_6_gram30_run : box27823_6_gram29_left.bind (run row27823Orientation.signs 2 0x91b881b3) = box27823_6_gram30_run0 :=
  box27823_6_gram30_run0_eq

private def box27823_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram30_run0 0 0 3 11 (-89973461138677) false).map Grid.toRows)
private def box27823_6_gram30_left : Option (Grid 12) := box27823_6_gram30_leftRows.map Grid.ofRows
private theorem box27823_6_gram30_left_eq : splitChild? row27823Orientation.signs box27823_6_gram30_run0 0 0 3 11 (-89973461138677) false = box27823_6_gram30_left := by decide +kernel

private def box27823_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram30_run0 0 0 3 11 (-89973461138677) true).map Grid.toRows)
private def box27823_6_gram30_right : Option (Grid 12) := box27823_6_gram30_rightRows.map Grid.ofRows
private theorem box27823_6_gram30_right_eq : splitChild? row27823Orientation.signs box27823_6_gram30_run0 0 0 3 11 (-89973461138677) true = box27823_6_gram30_right := by decide +kernel

private def box27823_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram30_left.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193903121b061b898b391b3b25343b1b031))).map Grid.toRows)
private def box27823_6_gram31_run0 : Option (Grid 12) := box27823_6_gram31_run0Rows.map Grid.ofRows
private theorem box27823_6_gram31_run0_eq : (box27823_6_gram30_left.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193903121b061b898b391b3b25343b1b031)) = box27823_6_gram31_run0 := by decide +kernel

private theorem box27823_6_gram31_run : box27823_6_gram30_left.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193903121b061b898b391b3b25343b1b031) = box27823_6_gram31_run0 :=
  box27823_6_gram31_run0_eq

def box27823_6_gram31 : Tree 12 := .close 17 0xa094a06260b1a981a28161a8a18484938193903121b061b898b391b3b25343b1b031
private theorem box27823_6_gram31_checked : box27823_6_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram31_run (by decide +kernel)

private def box27823_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram30_right.bind (run row27823Orientation.signs 22 0xa094a06260b1a981a28161a8a1848493819382b1439121b061b8a19498b391b381b3b253905353b150b1b031))).map Grid.toRows)
private def box27823_6_gram32_run0 : Option (Grid 12) := box27823_6_gram32_run0Rows.map Grid.ofRows
private theorem box27823_6_gram32_run0_eq : (box27823_6_gram30_right.bind (run row27823Orientation.signs 22 0xa094a06260b1a981a28161a8a1848493819382b1439121b061b8a19498b391b381b3b253905353b150b1b031)) = box27823_6_gram32_run0 := by decide +kernel

private theorem box27823_6_gram32_run : box27823_6_gram30_right.bind (run row27823Orientation.signs 22 0xa094a06260b1a981a28161a8a1848493819382b1439121b061b8a19498b391b381b3b253905353b150b1b031) = box27823_6_gram32_run0 :=
  box27823_6_gram32_run0_eq

def box27823_6_gram32 : Tree 12 := .close 22 0xa094a06260b1a981a28161a8a1848493819382b1439121b061b8a19498b391b381b3b253905353b150b1b031
private theorem box27823_6_gram32_checked : box27823_6_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram32_run (by decide +kernel)

def box27823_6_gram30 : Tree 12 := .split 2 0x91b881b3 3 11 (-89973461138677) box27823_6_gram31 box27823_6_gram32
private theorem box27823_6_gram30_checked : box27823_6_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram30_run box27823_6_gram30_left_eq box27823_6_gram30_right_eq box27823_6_gram31_checked box27823_6_gram32_checked

private def box27823_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram29_right.bind (run row27823Orientation.signs 9 0x3210a186618464a861b3849384b143b1b041))).map Grid.toRows)
private def box27823_6_gram33_run0 : Option (Grid 12) := box27823_6_gram33_run0Rows.map Grid.ofRows
private theorem box27823_6_gram33_run0_eq : (box27823_6_gram29_right.bind (run row27823Orientation.signs 9 0x3210a186618464a861b3849384b143b1b041)) = box27823_6_gram33_run0 := by decide +kernel

private theorem box27823_6_gram33_run : box27823_6_gram29_right.bind (run row27823Orientation.signs 9 0x3210a186618464a861b3849384b143b1b041) = box27823_6_gram33_run0 :=
  box27823_6_gram33_run0_eq

private def box27823_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram33_run0 0 0 3 11 (-89973461138677) false).map Grid.toRows)
private def box27823_6_gram33_left : Option (Grid 12) := box27823_6_gram33_leftRows.map Grid.ofRows
private theorem box27823_6_gram33_left_eq : splitChild? row27823Orientation.signs box27823_6_gram33_run0 0 0 3 11 (-89973461138677) false = box27823_6_gram33_left := by decide +kernel

private def box27823_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram33_run0 0 0 3 11 (-89973461138677) true).map Grid.toRows)
private def box27823_6_gram33_right : Option (Grid 12) := box27823_6_gram33_rightRows.map Grid.ofRows
private theorem box27823_6_gram33_right_eq : splitChild? row27823Orientation.signs box27823_6_gram33_run0 0 0 3 11 (-89973461138677) true = box27823_6_gram33_right := by decide +kernel

private def box27823_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram33_left.bind (run row27823Orientation.signs 22 0x9140913090a49083a0628091a25360b4a394a5b1a98164a8a18484934031325098b391b3b49343b150b1b031))).map Grid.toRows)
private def box27823_6_gram34_run0 : Option (Grid 12) := box27823_6_gram34_run0Rows.map Grid.ofRows
private theorem box27823_6_gram34_run0_eq : (box27823_6_gram33_left.bind (run row27823Orientation.signs 22 0x9140913090a49083a0628091a25360b4a394a5b1a98164a8a18484934031325098b391b3b49343b150b1b031)) = box27823_6_gram34_run0 := by decide +kernel

private theorem box27823_6_gram34_run : box27823_6_gram33_left.bind (run row27823Orientation.signs 22 0x9140913090a49083a0628091a25360b4a394a5b1a98164a8a18484934031325098b391b3b49343b150b1b031) = box27823_6_gram34_run0 :=
  box27823_6_gram34_run0_eq

def box27823_6_gram34 : Tree 12 := .close 22 0x9140913090a49083a0628091a25360b4a394a5b1a98164a8a18484934031325098b391b3b49343b150b1b031
private theorem box27823_6_gram34_checked : box27823_6_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram34_run (by decide +kernel)

private def box27823_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram33_right.bind (run row27823Orientation.signs 24 0xa0949083a062a981a28080a4a094a1848493a06260b18091a981a28121b061a8a18498b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_6_gram35_run0 : Option (Grid 12) := box27823_6_gram35_run0Rows.map Grid.ofRows
private theorem box27823_6_gram35_run0_eq : (box27823_6_gram33_right.bind (run row27823Orientation.signs 24 0xa0949083a062a981a28080a4a094a1848493a06260b18091a981a28121b061a8a18498b391b381b380b3b25353b1b031)) = box27823_6_gram35_run0 := by decide +kernel

private theorem box27823_6_gram35_run : box27823_6_gram33_right.bind (run row27823Orientation.signs 24 0xa0949083a062a981a28080a4a094a1848493a06260b18091a981a28121b061a8a18498b391b381b380b3b25353b1b031) = box27823_6_gram35_run0 :=
  box27823_6_gram35_run0_eq

def box27823_6_gram35 : Tree 12 := .close 24 0xa0949083a062a981a28080a4a094a1848493a06260b18091a981a28121b061a8a18498b391b381b380b3b25353b1b031
private theorem box27823_6_gram35_checked : box27823_6_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram35_run (by decide +kernel)

def box27823_6_gram33 : Tree 12 := .split 9 0x3210a186618464a861b3849384b143b1b041 3 11 (-89973461138677) box27823_6_gram34 box27823_6_gram35
private theorem box27823_6_gram33_checked : box27823_6_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram33_run box27823_6_gram33_left_eq box27823_6_gram33_right_eq box27823_6_gram34_checked box27823_6_gram35_checked

def box27823_6_gram29 : Tree 12 := .split 1 0x98b3 1 11 (85654690682533) box27823_6_gram30 box27823_6_gram33
private theorem box27823_6_gram29_checked : box27823_6_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram29_run box27823_6_gram29_left_eq box27823_6_gram29_right_eq box27823_6_gram30_checked box27823_6_gram33_checked

private def box27823_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8))).map Grid.toRows)
private def box27823_6_gram36_run0 : Option (Grid 12) := box27823_6_gram36_run0Rows.map Grid.ofRows
private theorem box27823_6_gram36_run0_eq : (box27823_6_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8)) = box27823_6_gram36_run0 := by decide +kernel

private theorem box27823_6_gram36_run : box27823_6_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8) = box27823_6_gram36_run0 :=
  box27823_6_gram36_run0_eq

private def box27823_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram36_run0 0 0 1 11 (85654690682533) false).map Grid.toRows)
private def box27823_6_gram36_left : Option (Grid 12) := box27823_6_gram36_leftRows.map Grid.ofRows
private theorem box27823_6_gram36_left_eq : splitChild? row27823Orientation.signs box27823_6_gram36_run0 0 0 1 11 (85654690682533) false = box27823_6_gram36_left := by decide +kernel

private def box27823_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram36_run0 0 0 1 11 (85654690682533) true).map Grid.toRows)
private def box27823_6_gram36_right : Option (Grid 12) := box27823_6_gram36_rightRows.map Grid.ofRows
private theorem box27823_6_gram36_right_eq : splitChild? row27823Orientation.signs box27823_6_gram36_run0 0 0 1 11 (85654690682533) true = box27823_6_gram36_right := by decide +kernel

private def box27823_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram36_left.bind (run row27823Orientation.signs 9 0xb251502161b0321061b821b0b210b253b031))).map Grid.toRows)
private def box27823_6_gram37_run0 : Option (Grid 12) := box27823_6_gram37_run0Rows.map Grid.ofRows
private theorem box27823_6_gram37_run0_eq : (box27823_6_gram36_left.bind (run row27823Orientation.signs 9 0xb251502161b0321061b821b0b210b253b031)) = box27823_6_gram37_run0 := by decide +kernel

private theorem box27823_6_gram37_run : box27823_6_gram36_left.bind (run row27823Orientation.signs 9 0xb251502161b0321061b821b0b210b253b031) = box27823_6_gram37_run0 :=
  box27823_6_gram37_run0_eq

private def box27823_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram37_run0 0 0 3 11 (-69999360266477) false).map Grid.toRows)
private def box27823_6_gram37_left : Option (Grid 12) := box27823_6_gram37_leftRows.map Grid.ofRows
private theorem box27823_6_gram37_left_eq : splitChild? row27823Orientation.signs box27823_6_gram37_run0 0 0 3 11 (-69999360266477) false = box27823_6_gram37_left := by decide +kernel

private def box27823_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram37_run0 0 0 3 11 (-69999360266477) true).map Grid.toRows)
private def box27823_6_gram37_right : Option (Grid 12) := box27823_6_gram37_rightRows.map Grid.ofRows
private theorem box27823_6_gram37_right_eq : splitChild? row27823Orientation.signs box27823_6_gram37_run0 0 0 3 11 (-69999360266477) true = box27823_6_gram37_right := by decide +kernel

private def box27823_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram37_left.bind (run row27823Orientation.signs 26 0xb1622130321061a83295a184925321b0849092b6a19481939681b251903161b021b061b898b395b391b381b380b353b160b1b031))).map Grid.toRows)
private def box27823_6_gram38_run0 : Option (Grid 12) := box27823_6_gram38_run0Rows.map Grid.ofRows
private theorem box27823_6_gram38_run0_eq : (box27823_6_gram37_left.bind (run row27823Orientation.signs 26 0xb1622130321061a83295a184925321b0849092b6a19481939681b251903161b021b061b898b395b391b381b380b353b160b1b031)) = box27823_6_gram38_run0 := by decide +kernel

private theorem box27823_6_gram38_run : box27823_6_gram37_left.bind (run row27823Orientation.signs 26 0xb1622130321061a83295a184925321b0849092b6a19481939681b251903161b021b061b898b395b391b381b380b353b160b1b031) = box27823_6_gram38_run0 :=
  box27823_6_gram38_run0_eq

def box27823_6_gram38 : Tree 12 := .close 26 0xb1622130321061a83295a184925321b0849092b6a19481939681b251903161b021b061b898b395b391b381b380b353b160b1b031
private theorem box27823_6_gram38_checked : box27823_6_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram38_run (by decide +kernel)

private def box27823_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031))).map Grid.toRows)
private def box27823_6_gram39_run0 : Option (Grid 12) := box27823_6_gram39_run0Rows.map Grid.ofRows
private theorem box27823_6_gram39_run0_eq : (box27823_6_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031)) = box27823_6_gram39_run0 := by decide +kernel

private theorem box27823_6_gram39_run : box27823_6_gram37_right.bind (run row27823Orientation.signs 23 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031) = box27823_6_gram39_run0 :=
  box27823_6_gram39_run0_eq

def box27823_6_gram39 : Tree 12 := .close 23 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3905353b132b160b150b1b031
private theorem box27823_6_gram39_checked : box27823_6_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram39_run (by decide +kernel)

def box27823_6_gram37 : Tree 12 := .split 9 0xb251502161b0321061b821b0b210b253b031 3 11 (-69999360266477) box27823_6_gram38 box27823_6_gram39
private theorem box27823_6_gram37_checked : box27823_6_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram37_run box27823_6_gram37_left_eq box27823_6_gram37_right_eq box27823_6_gram38_checked box27823_6_gram39_checked

private theorem box27823_6_gram40_run : box27823_6_gram36_right.bind (run row27823Orientation.signs 0 0x0) = box27823_6_gram36_right :=
  run_from_zero row27823Orientation.signs 0 box27823_6_gram36_right

private def box27823_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram36_right 0 0 3 11 (-69999360266477) false).map Grid.toRows)
private def box27823_6_gram40_left : Option (Grid 12) := box27823_6_gram40_leftRows.map Grid.ofRows
private theorem box27823_6_gram40_left_eq : splitChild? row27823Orientation.signs box27823_6_gram36_right 0 0 3 11 (-69999360266477) false = box27823_6_gram40_left := by decide +kernel

private def box27823_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram36_right 0 0 3 11 (-69999360266477) true).map Grid.toRows)
private def box27823_6_gram40_right : Option (Grid 12) := box27823_6_gram40_rightRows.map Grid.ofRows
private theorem box27823_6_gram40_right_eq : splitChild? row27823Orientation.signs box27823_6_gram36_right 0 0 3 11 (-69999360266477) true = box27823_6_gram40_right := by decide +kernel

private def box27823_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram40_left.bind (run row27823Orientation.signs 2 0x61b881b3))).map Grid.toRows)
private def box27823_6_gram41_run0 : Option (Grid 12) := box27823_6_gram41_run0Rows.map Grid.ofRows
private theorem box27823_6_gram41_run0_eq : (box27823_6_gram40_left.bind (run row27823Orientation.signs 2 0x61b881b3)) = box27823_6_gram41_run0 := by decide +kernel

private theorem box27823_6_gram41_run : box27823_6_gram40_left.bind (run row27823Orientation.signs 2 0x61b881b3) = box27823_6_gram41_run0 :=
  box27823_6_gram41_run0_eq

private def box27823_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram41_run0 0 0 1 11 (95149231681482) false).map Grid.toRows)
private def box27823_6_gram41_left : Option (Grid 12) := box27823_6_gram41_leftRows.map Grid.ofRows
private theorem box27823_6_gram41_left_eq : splitChild? row27823Orientation.signs box27823_6_gram41_run0 0 0 1 11 (95149231681482) false = box27823_6_gram41_left := by decide +kernel

private def box27823_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram41_run0 0 0 1 11 (95149231681482) true).map Grid.toRows)
private def box27823_6_gram41_right : Option (Grid 12) := box27823_6_gram41_rightRows.map Grid.ofRows
private theorem box27823_6_gram41_right_eq : splitChild? row27823Orientation.signs box27823_6_gram41_run0 0 0 1 11 (95149231681482) true = box27823_6_gram41_right := by decide +kernel

private def box27823_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram41_left.bind (run row27823Orientation.signs 17 0xa82121b0a1848493a18282b14391b26161b021b0b21091b381b3b25384b153b1b031))).map Grid.toRows)
private def box27823_6_gram42_run0 : Option (Grid 12) := box27823_6_gram42_run0Rows.map Grid.ofRows
private theorem box27823_6_gram42_run0_eq : (box27823_6_gram41_left.bind (run row27823Orientation.signs 17 0xa82121b0a1848493a18282b14391b26161b021b0b21091b381b3b25384b153b1b031)) = box27823_6_gram42_run0 := by decide +kernel

private theorem box27823_6_gram42_run : box27823_6_gram41_left.bind (run row27823Orientation.signs 17 0xa82121b0a1848493a18282b14391b26161b021b0b21091b381b3b25384b153b1b031) = box27823_6_gram42_run0 :=
  box27823_6_gram42_run0_eq

def box27823_6_gram42 : Tree 12 := .close 17 0xa82121b0a1848493a18282b14391b26161b021b0b21091b381b3b25384b153b1b031
private theorem box27823_6_gram42_checked : box27823_6_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram42_run (by decide +kernel)

private def box27823_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram41_right.bind (run row27823Orientation.signs 32 0x9120921021a792b671b5a184a2b3b253925390538491ba81b7819681b26161b021b0325061b871b5b785a3b495b385b391b381b3b4938493b25384b1a3b153b143b160b150b1ba81b781b031))).map Grid.toRows)
private def box27823_6_gram43_run0 : Option (Grid 12) := box27823_6_gram43_run0Rows.map Grid.ofRows
private theorem box27823_6_gram43_run0_eq : (box27823_6_gram41_right.bind (run row27823Orientation.signs 32 0x9120921021a792b671b5a184a2b3b253925390538491ba81b7819681b26161b021b0325061b871b5b785a3b495b385b391b381b3b4938493b25384b1a3b153b143b160b150b1ba81b781b031)) = box27823_6_gram43_run0 := by decide +kernel

private def box27823_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram43_run0.bind (run row27823Orientation.signs 6 0x9120921021a792b671b5a184))).map Grid.toRows)
private def box27823_6_gram43_run32 : Option (Grid 12) := box27823_6_gram43_run32Rows.map Grid.ofRows
private theorem box27823_6_gram43_run32_eq : (box27823_6_gram43_run0.bind (run row27823Orientation.signs 6 0x9120921021a792b671b5a184)) = box27823_6_gram43_run32 := by decide +kernel

private theorem box27823_6_gram43_run : box27823_6_gram41_right.bind (run row27823Orientation.signs 38 0x9120921021a792b671b5a184a2b3b253925390538491ba81b7819681b26161b021b0325061b871b5b785a3b495b385b391b381b3b4938493b25384b1a3b153b143b160b150b1ba81b781b031) = box27823_6_gram43_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0x9120921021a792b671b5a184a2b3b253925390538491ba81b7819681b26161b021b0325061b871b5b785a3b495b385b391b381b3b4938493b25384b1a3b153b143b160b150b1ba81b781b031 box27823_6_gram43_run0_eq (box27823_6_gram43_run32_eq)

def box27823_6_gram43 : Tree 12 := .close 38 0x9120921021a792b671b5a184a2b3b253925390538491ba81b7819681b26161b021b0325061b871b5b785a3b495b385b391b381b3b4938493b25384b1a3b153b143b160b150b1ba81b781b031
private theorem box27823_6_gram43_checked : box27823_6_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram43_run (by decide +kernel)

def box27823_6_gram41 : Tree 12 := .split 2 0x61b881b3 1 11 (95149231681482) box27823_6_gram42 box27823_6_gram43
private theorem box27823_6_gram41_checked : box27823_6_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram41_run box27823_6_gram41_left_eq box27823_6_gram41_right_eq box27823_6_gram42_checked box27823_6_gram43_checked

private def box27823_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram40_right.bind (run row27823Orientation.signs 28 0xa094a06260b1a981a281826121b061a8a184403161b08490819360b143918091b261903161b021b061b898b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_6_gram44_run0 : Option (Grid 12) := box27823_6_gram44_run0Rows.map Grid.ofRows
private theorem box27823_6_gram44_run0_eq : (box27823_6_gram40_right.bind (run row27823Orientation.signs 28 0xa094a06260b1a981a281826121b061a8a184403161b08490819360b143918091b261903161b021b061b898b391b381b380b3b25353b1b031)) = box27823_6_gram44_run0 := by decide +kernel

private theorem box27823_6_gram44_run : box27823_6_gram40_right.bind (run row27823Orientation.signs 28 0xa094a06260b1a981a281826121b061a8a184403161b08490819360b143918091b261903161b021b061b898b391b381b380b3b25353b1b031) = box27823_6_gram44_run0 :=
  box27823_6_gram44_run0_eq

def box27823_6_gram44 : Tree 12 := .close 28 0xa094a06260b1a981a281826121b061a8a184403161b08490819360b143918091b261903161b021b061b898b391b381b380b3b25353b1b031
private theorem box27823_6_gram44_checked : box27823_6_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram44_run (by decide +kernel)

def box27823_6_gram40 : Tree 12 := .split 0 0x0 3 11 (-69999360266477) box27823_6_gram41 box27823_6_gram44
private theorem box27823_6_gram40_checked : box27823_6_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram40_run box27823_6_gram40_left_eq box27823_6_gram40_right_eq box27823_6_gram41_checked box27823_6_gram44_checked

def box27823_6_gram36 : Tree 12 := .split 2 0x8593a3b8 1 11 (85654690682533) box27823_6_gram37 box27823_6_gram40
private theorem box27823_6_gram36_checked : box27823_6_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram36_run box27823_6_gram36_left_eq box27823_6_gram36_right_eq box27823_6_gram37_checked box27823_6_gram40_checked

def box27823_6_gram28 : Tree 12 := .split 1 0xb041 3 11 (-79986410702577) box27823_6_gram29 box27823_6_gram36
private theorem box27823_6_gram28_checked : box27823_6_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram28_run box27823_6_gram28_left_eq box27823_6_gram28_right_eq box27823_6_gram29_checked box27823_6_gram36_checked

def box27823_6_gram22 : Tree 12 := .split 0 0x0 1 11 (66665608684635) box27823_6_gram23 box27823_6_gram28
private theorem box27823_6_gram22_checked : box27823_6_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram22_run box27823_6_gram22_left_eq box27823_6_gram22_right_eq box27823_6_gram23_checked box27823_6_gram28_checked

private def box27823_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram21_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_6_gram45_run0 : Option (Grid 12) := box27823_6_gram45_run0Rows.map Grid.ofRows
private theorem box27823_6_gram45_run0_eq : (box27823_6_gram21_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_6_gram45_run0 := by decide +kernel

private theorem box27823_6_gram45_run : box27823_6_gram21_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_6_gram45_run0 :=
  box27823_6_gram45_run0_eq

def box27823_6_gram45 : Tree 12 := .close 1 0x98b3
private theorem box27823_6_gram45_checked : box27823_6_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram45_run (by decide +kernel)

def box27823_6_gram21 : Tree 12 := .split 0 0x0 3 11 (-60012309830377) box27823_6_gram22 box27823_6_gram45
private theorem box27823_6_gram21_checked : box27823_6_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram21_run box27823_6_gram21_left_eq box27823_6_gram21_right_eq box27823_6_gram22_checked box27823_6_gram45_checked

private def box27823_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_6_gram46_run0 : Option (Grid 12) := box27823_6_gram46_run0Rows.map Grid.ofRows
private theorem box27823_6_gram46_run0_eq : (box27823_6_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041)) = box27823_6_gram46_run0 := by decide +kernel

private theorem box27823_6_gram46_run : box27823_6_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041) = box27823_6_gram46_run0 :=
  box27823_6_gram46_run0_eq

private def box27823_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram46_run0 0 0 3 11 (-60012309830377) false).map Grid.toRows)
private def box27823_6_gram46_left : Option (Grid 12) := box27823_6_gram46_leftRows.map Grid.ofRows
private theorem box27823_6_gram46_left_eq : splitChild? row27823Orientation.signs box27823_6_gram46_run0 0 0 3 11 (-60012309830377) false = box27823_6_gram46_left := by decide +kernel

private def box27823_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram46_run0 0 0 3 11 (-60012309830377) true).map Grid.toRows)
private def box27823_6_gram46_right : Option (Grid 12) := box27823_6_gram46_rightRows.map Grid.ofRows
private theorem box27823_6_gram46_right_eq : splitChild? row27823Orientation.signs box27823_6_gram46_run0 0 0 3 11 (-60012309830377) true = box27823_6_gram46_right := by decide +kernel

private def box27823_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram46_left.bind (run row27823Orientation.signs 6 0xa04173b8a18491b3849343b1))).map Grid.toRows)
private def box27823_6_gram47_run0 : Option (Grid 12) := box27823_6_gram47_run0Rows.map Grid.ofRows
private theorem box27823_6_gram47_run0_eq : (box27823_6_gram46_left.bind (run row27823Orientation.signs 6 0xa04173b8a18491b3849343b1)) = box27823_6_gram47_run0 := by decide +kernel

private theorem box27823_6_gram47_run : box27823_6_gram46_left.bind (run row27823Orientation.signs 6 0xa04173b8a18491b3849343b1) = box27823_6_gram47_run0 :=
  box27823_6_gram47_run0_eq

private def box27823_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram47_run0 0 0 1 11 (138099417928143) false).map Grid.toRows)
private def box27823_6_gram47_left : Option (Grid 12) := box27823_6_gram47_leftRows.map Grid.ofRows
private theorem box27823_6_gram47_left_eq : splitChild? row27823Orientation.signs box27823_6_gram47_run0 0 0 1 11 (138099417928143) false = box27823_6_gram47_left := by decide +kernel

private def box27823_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram47_run0 0 0 1 11 (138099417928143) true).map Grid.toRows)
private def box27823_6_gram47_right : Option (Grid 12) := box27823_6_gram47_rightRows.map Grid.ofRows
private theorem box27823_6_gram47_right_eq : splitChild? row27823Orientation.signs box27823_6_gram47_run0 0 0 1 11 (138099417928143) true = box27823_6_gram47_right := by decide +kernel

private def box27823_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram47_left.bind (run row27823Orientation.signs 5 0xa9813210a281215064a8))).map Grid.toRows)
private def box27823_6_gram48_run0 : Option (Grid 12) := box27823_6_gram48_run0Rows.map Grid.ofRows
private theorem box27823_6_gram48_run0_eq : (box27823_6_gram47_left.bind (run row27823Orientation.signs 5 0xa9813210a281215064a8)) = box27823_6_gram48_run0 := by decide +kernel

private theorem box27823_6_gram48_run : box27823_6_gram47_left.bind (run row27823Orientation.signs 5 0xa9813210a281215064a8) = box27823_6_gram48_run0 :=
  box27823_6_gram48_run0_eq

private def box27823_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram48_run0 0 0 3 11 (-79986410702577) false).map Grid.toRows)
private def box27823_6_gram48_left : Option (Grid 12) := box27823_6_gram48_leftRows.map Grid.ofRows
private theorem box27823_6_gram48_left_eq : splitChild? row27823Orientation.signs box27823_6_gram48_run0 0 0 3 11 (-79986410702577) false = box27823_6_gram48_left := by decide +kernel

private def box27823_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram48_run0 0 0 3 11 (-79986410702577) true).map Grid.toRows)
private def box27823_6_gram48_right : Option (Grid 12) := box27823_6_gram48_rightRows.map Grid.ofRows
private theorem box27823_6_gram48_right_eq : splitChild? row27823Orientation.signs box27823_6_gram48_run0 0 0 3 11 (-79986410702577) true = box27823_6_gram48_right := by decide +kernel

private def box27823_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram48_left.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a394a094a372a062a981a2812130321021a760b4a1848493a2534031325073b864a8a3b4a39498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_6_gram49_run0 : Option (Grid 12) := box27823_6_gram49_run0Rows.map Grid.ofRows
private theorem box27823_6_gram49_run0_eq : (box27823_6_gram48_left.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a394a094a372a062a981a2812130321021a760b4a1848493a2534031325073b864a8a3b4a39498b391b3b493849343b150b1b031)) = box27823_6_gram49_run0 := by decide +kernel

private theorem box27823_6_gram49_run : box27823_6_gram48_left.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a394a094a372a062a981a2812130321021a760b4a1848493a2534031325073b864a8a3b4a39498b391b3b493849343b150b1b031) = box27823_6_gram49_run0 :=
  box27823_6_gram49_run0_eq

def box27823_6_gram49 : Tree 12 := .close 32 0xa062a2312130a310321021a7a394a094a372a062a981a2812130321021a760b4a1848493a2534031325073b864a8a3b4a39498b391b3b493849343b150b1b031
private theorem box27823_6_gram49_checked : box27823_6_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram49_run (by decide +kernel)

private def box27823_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram48_right.bind (run row27823Orientation.signs 3 0x63b898b391b3))).map Grid.toRows)
private def box27823_6_gram50_run0 : Option (Grid 12) := box27823_6_gram50_run0Rows.map Grid.ofRows
private theorem box27823_6_gram50_run0_eq : (box27823_6_gram48_right.bind (run row27823Orientation.signs 3 0x63b898b391b3)) = box27823_6_gram50_run0 := by decide +kernel

private theorem box27823_6_gram50_run : box27823_6_gram48_right.bind (run row27823Orientation.signs 3 0x63b898b391b3) = box27823_6_gram50_run0 :=
  box27823_6_gram50_run0_eq

private def box27823_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram50_run0 0 0 1 11 (121371595304287) false).map Grid.toRows)
private def box27823_6_gram50_left : Option (Grid 12) := box27823_6_gram50_leftRows.map Grid.ofRows
private theorem box27823_6_gram50_left_eq : splitChild? row27823Orientation.signs box27823_6_gram50_run0 0 0 1 11 (121371595304287) false = box27823_6_gram50_left := by decide +kernel

private def box27823_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram50_run0 0 0 1 11 (121371595304287) true).map Grid.toRows)
private def box27823_6_gram50_right : Option (Grid 12) := box27823_6_gram50_rightRows.map Grid.ofRows
private theorem box27823_6_gram50_right_eq : splitChild? row27823Orientation.signs box27823_6_gram50_run0 0 0 1 11 (121371595304287) true = box27823_6_gram50_right := by decide +kernel

private def box27823_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram50_left.bind (run row27823Orientation.signs 32 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a28182b3b48140313250215061a8a18480b3849384b143b150b1b031))).map Grid.toRows)
private def box27823_6_gram51_run0 : Option (Grid 12) := box27823_6_gram51_run0Rows.map Grid.ofRows
private theorem box27823_6_gram51_run0_eq : (box27823_6_gram50_left.bind (run row27823Orientation.signs 32 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a28182b3b48140313250215061a8a18480b3849384b143b150b1b031)) = box27823_6_gram51_run0 := by decide +kernel

private def box27823_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram51_run0.bind (run row27823Orientation.signs 32 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a7))).map Grid.toRows)
private def box27823_6_gram51_run32 : Option (Grid 12) := box27823_6_gram51_run32Rows.map Grid.ofRows
private theorem box27823_6_gram51_run32_eq : (box27823_6_gram51_run0.bind (run row27823Orientation.signs 32 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a7)) = box27823_6_gram51_run32 := by decide +kernel

private def box27823_6_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram51_run32.bind (run row27823Orientation.signs 16 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210))).map Grid.toRows)
private def box27823_6_gram51_run64 : Option (Grid 12) := box27823_6_gram51_run64Rows.map Grid.ofRows
private theorem box27823_6_gram51_run64_eq : (box27823_6_gram51_run32.bind (run row27823Orientation.signs 16 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210)) = box27823_6_gram51_run64 := by decide +kernel

private theorem box27823_6_gram51_run : box27823_6_gram50_left.bind (run row27823Orientation.signs 80 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a28182b3b48140313250215061a8a18480b3849384b143b150b1b031) = box27823_6_gram51_run64 :=
  run_from_eq row27823Orientation.signs 32 48 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a28182b3b48140313250215061a8a18480b3849384b143b150b1b031 box27823_6_gram51_run0_eq (run_from_eq row27823Orientation.signs 32 16 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a7 box27823_6_gram51_run32_eq (box27823_6_gram51_run64_eq))

private def box27823_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram51_run64 0 0 3 11 (-69999360266477) false).map Grid.toRows)
private def box27823_6_gram51_left : Option (Grid 12) := box27823_6_gram51_leftRows.map Grid.ofRows
private theorem box27823_6_gram51_left_eq : splitChild? row27823Orientation.signs box27823_6_gram51_run64 0 0 3 11 (-69999360266477) false = box27823_6_gram51_left := by decide +kernel

private def box27823_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_6_gram51_run64 0 0 3 11 (-69999360266477) true).map Grid.toRows)
private def box27823_6_gram51_right : Option (Grid 12) := box27823_6_gram51_rightRows.map Grid.ofRows
private theorem box27823_6_gram51_right_eq : splitChild? row27823Orientation.signs box27823_6_gram51_run64 0 0 3 11 (-69999360266477) true = box27823_6_gram51_right := by decide +kernel

private def box27823_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram51_left.bind (run row27823Orientation.signs 2 0x84208210))).map Grid.toRows)
private def box27823_6_gram52_run0 : Option (Grid 12) := box27823_6_gram52_run0Rows.map Grid.ofRows
private theorem box27823_6_gram52_run0_eq : (box27823_6_gram51_left.bind (run row27823Orientation.signs 2 0x84208210)) = box27823_6_gram52_run0 := by decide +kernel

private theorem box27823_6_gram52_run : box27823_6_gram51_left.bind (run row27823Orientation.signs 2 0x84208210) = box27823_6_gram52_run0 :=
  box27823_6_gram52_run0_eq

def box27823_6_gram52 : Tree 12 := .close 2 0x84208210
private theorem box27823_6_gram52_checked : box27823_6_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27823_6_gram52_run (by decide +kernel)

private def box27823_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram51_right.bind (run row27823Orientation.signs 2 0x84208210))).map Grid.toRows)
private def box27823_6_gram53_run0 : Option (Grid 12) := box27823_6_gram53_run0Rows.map Grid.ofRows
private theorem box27823_6_gram53_run0_eq : (box27823_6_gram51_right.bind (run row27823Orientation.signs 2 0x84208210)) = box27823_6_gram53_run0 := by decide +kernel

private theorem box27823_6_gram53_run : box27823_6_gram51_right.bind (run row27823Orientation.signs 2 0x84208210) = box27823_6_gram53_run0 :=
  box27823_6_gram53_run0_eq

def box27823_6_gram53 : Tree 12 := .close 2 0x84208210
private theorem box27823_6_gram53_checked : box27823_6_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram53_run (by decide +kernel)

def box27823_6_gram51 : Tree 12 := .split 80 0x40a842b621b661b580a480b38493a062653243b160b1a2814231b4a084a0b210321082a6b0a4a06260b1a28161b582b365322130b210321021a76372a281827121304210321021a782b3a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a28182b3b48140313250215061a8a18480b3849384b143b150b1b031 3 11 (-69999360266477) box27823_6_gram52 box27823_6_gram53
private theorem box27823_6_gram51_checked : box27823_6_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram51_run box27823_6_gram51_left_eq box27823_6_gram51_right_eq box27823_6_gram52_checked box27823_6_gram53_checked

private def box27823_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram50_right.bind (run row27823Orientation.signs 25 0xa0949083a0628091a981a2818271403182302130321021a771b581b460b4a18491b380b3849384b143b1b781b041b431b031))).map Grid.toRows)
private def box27823_6_gram54_run0 : Option (Grid 12) := box27823_6_gram54_run0Rows.map Grid.ofRows
private theorem box27823_6_gram54_run0_eq : (box27823_6_gram50_right.bind (run row27823Orientation.signs 25 0xa0949083a0628091a981a2818271403182302130321021a771b581b460b4a18491b380b3849384b143b1b781b041b431b031)) = box27823_6_gram54_run0 := by decide +kernel

private theorem box27823_6_gram54_run : box27823_6_gram50_right.bind (run row27823Orientation.signs 25 0xa0949083a0628091a981a2818271403182302130321021a771b581b460b4a18491b380b3849384b143b1b781b041b431b031) = box27823_6_gram54_run0 :=
  box27823_6_gram54_run0_eq

def box27823_6_gram54 : Tree 12 := .close 25 0xa0949083a0628091a981a2818271403182302130321021a771b581b460b4a18491b380b3849384b143b1b781b041b431b031
private theorem box27823_6_gram54_checked : box27823_6_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram54_run (by decide +kernel)

def box27823_6_gram50 : Tree 12 := .split 3 0x63b898b391b3 1 11 (121371595304287) box27823_6_gram51 box27823_6_gram54
private theorem box27823_6_gram50_checked : box27823_6_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram50_run box27823_6_gram50_left_eq box27823_6_gram50_right_eq box27823_6_gram51_checked box27823_6_gram54_checked

def box27823_6_gram48 : Tree 12 := .split 5 0xa9813210a281215064a8 3 11 (-79986410702577) box27823_6_gram49 box27823_6_gram50
private theorem box27823_6_gram48_checked : box27823_6_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram47_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram48_run box27823_6_gram48_left_eq box27823_6_gram48_right_eq box27823_6_gram49_checked box27823_6_gram50_checked

private def box27823_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram47_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_6_gram55_run0 : Option (Grid 12) := box27823_6_gram55_run0Rows.map Grid.ofRows
private theorem box27823_6_gram55_run0_eq : (box27823_6_gram47_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_6_gram55_run0 := by decide +kernel

private theorem box27823_6_gram55_run : box27823_6_gram47_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_6_gram55_run0 :=
  box27823_6_gram55_run0_eq

def box27823_6_gram55 : Tree 12 := .close 1 0x43b1
private theorem box27823_6_gram55_checked : box27823_6_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram55_run (by decide +kernel)

def box27823_6_gram47 : Tree 12 := .split 6 0xa04173b8a18491b3849343b1 1 11 (138099417928143) box27823_6_gram48 box27823_6_gram55
private theorem box27823_6_gram47_checked : box27823_6_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box27823_6_gram47_run box27823_6_gram47_left_eq box27823_6_gram47_right_eq box27823_6_gram48_checked box27823_6_gram55_checked

private def box27823_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_6_gram46_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_6_gram56_run0 : Option (Grid 12) := box27823_6_gram56_run0Rows.map Grid.ofRows
private theorem box27823_6_gram56_run0_eq : (box27823_6_gram46_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_6_gram56_run0 := by decide +kernel

private theorem box27823_6_gram56_run : box27823_6_gram46_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_6_gram56_run0 :=
  box27823_6_gram56_run0_eq

def box27823_6_gram56 : Tree 12 := .close 1 0x98b3
private theorem box27823_6_gram56_checked : box27823_6_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box27823_6_gram56_run (by decide +kernel)

def box27823_6_gram46 : Tree 12 := .split 6 0xa1b871b584b1ba81b781b041 3 11 (-60012309830377) box27823_6_gram47 box27823_6_gram56
private theorem box27823_6_gram46_checked : box27823_6_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram46_run box27823_6_gram46_left_eq box27823_6_gram46_right_eq box27823_6_gram47_checked box27823_6_gram56_checked

def box27823_6_gram20 : Tree 12 := .split 3 0x63b898b3b093 1 11 (104643772680432) box27823_6_gram21 box27823_6_gram46
theorem box27823_6_gram20_checked : box27823_6_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_6_gram20_run box27823_6_gram20_left_eq box27823_6_gram20_right_eq box27823_6_gram21_checked box27823_6_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
