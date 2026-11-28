module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram1756_run : box17503_13_gram1755_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1755_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1755_left

private def box17503_13_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1756_left : Option (Grid 11) := box17503_13_gram1756_leftRows.map Grid.ofRows
private theorem box17503_13_gram1756_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_left 0 0 1 10 (113591201807175) false = box17503_13_gram1756_left := by decide +kernel

private def box17503_13_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1755_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1756_right : Option (Grid 11) := box17503_13_gram1756_rightRows.map Grid.ofRows
private theorem box17503_13_gram1756_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1755_left 0 0 1 10 (113591201807175) true = box17503_13_gram1756_right := by decide +kernel

private def box17503_13_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1756_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_13_gram1757_run0 : Option (Grid 11) := box17503_13_gram1757_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1757_run0_eq : (box17503_13_gram1756_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_13_gram1757_run0 := by decide +kernel

private theorem box17503_13_gram1757_run : box17503_13_gram1756_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_13_gram1757_run0 :=
  box17503_13_gram1757_run0_eq

private def box17503_13_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1757_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1757_left : Option (Grid 11) := box17503_13_gram1757_leftRows.map Grid.ofRows
private theorem box17503_13_gram1757_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1757_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1757_left := by decide +kernel

private def box17503_13_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1757_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1757_right : Option (Grid 11) := box17503_13_gram1757_rightRows.map Grid.ofRows
private theorem box17503_13_gram1757_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1757_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1757_right := by decide +kernel

private def box17503_13_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1757_left.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381a251904151a89184918387a184a1a3818031))).map Grid.toRows)
private def box17503_13_gram1758_run0 : Option (Grid 11) := box17503_13_gram1758_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1758_run0_eq : (box17503_13_gram1757_left.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381a251904151a89184918387a184a1a3818031)) = box17503_13_gram1758_run0 := by decide +kernel

private def box17503_13_gram1758_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1758_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381a251))).map Grid.toRows)
private def box17503_13_gram1758_run8 : Option (Grid 11) := box17503_13_gram1758_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1758_run8_eq : (box17503_13_gram1758_run0.bind (run row17503Orientation.signs 8 0x918393a8a9419183938191839381a251)) = box17503_13_gram1758_run8 := by decide +kernel

private theorem box17503_13_gram1758_run : box17503_13_gram1757_left.bind (run row17503Orientation.signs 16 0x918393a8a9419183938191839381a251904151a89184918387a184a1a3818031) = box17503_13_gram1758_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a9419183938191839381a251904151a89184918387a184a1a3818031 box17503_13_gram1758_run0_eq (box17503_13_gram1758_run8_eq)

private def box17503_13_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1758_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1758_left : Option (Grid 11) := box17503_13_gram1758_leftRows.map Grid.ofRows
private theorem box17503_13_gram1758_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1758_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1758_left := by decide +kernel

private def box17503_13_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1758_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1758_right : Option (Grid 11) := box17503_13_gram1758_rightRows.map Grid.ofRows
private theorem box17503_13_gram1758_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1758_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1758_right := by decide +kernel

private def box17503_13_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1758_left.bind (run row17503Orientation.signs 8 0x4098905240a150a892769285954397a154a143817251a94182a093a853a851a8918475a184a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1759_run0 : Option (Grid 11) := box17503_13_gram1759_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1759_run0_eq : (box17503_13_gram1758_left.bind (run row17503Orientation.signs 8 0x4098905240a150a892769285954397a154a143817251a94182a093a853a851a8918475a184a1a081a251a941)) = box17503_13_gram1759_run0 := by decide +kernel

private def box17503_13_gram1759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1759_run0.bind (run row17503Orientation.signs 8 0x4098905240a150a892769285954397a154a143817251a94182a093a8))).map Grid.toRows)
private def box17503_13_gram1759_run8 : Option (Grid 11) := box17503_13_gram1759_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1759_run8_eq : (box17503_13_gram1759_run0.bind (run row17503Orientation.signs 8 0x4098905240a150a892769285954397a154a143817251a94182a093a8)) = box17503_13_gram1759_run8 := by decide +kernel

private def box17503_13_gram1759_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1759_run8.bind (run row17503Orientation.signs 6 0x4098905240a150a892769285))).map Grid.toRows)
private def box17503_13_gram1759_run16 : Option (Grid 11) := box17503_13_gram1759_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1759_run16_eq : (box17503_13_gram1759_run8.bind (run row17503Orientation.signs 6 0x4098905240a150a892769285)) = box17503_13_gram1759_run16 := by decide +kernel

private theorem box17503_13_gram1759_run : box17503_13_gram1758_left.bind (run row17503Orientation.signs 22 0x4098905240a150a892769285954397a154a143817251a94182a093a853a851a8918475a184a1a081a251a941) = box17503_13_gram1759_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4098905240a150a892769285954397a154a143817251a94182a093a853a851a8918475a184a1a081a251a941 box17503_13_gram1759_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4098905240a150a892769285954397a154a143817251a94182a093a8 box17503_13_gram1759_run8_eq (box17503_13_gram1759_run16_eq))

def box17503_13_gram1759 : Tree 11 := .close 22 0x4098905240a150a892769285954397a154a143817251a94182a093a853a851a8918475a184a1a081a251a941
private theorem box17503_13_gram1759_checked : box17503_13_gram1759.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1758_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1759_run (by decide +kernel)

private def box17503_13_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1758_right.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a093a853a851a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1760_run0 : Option (Grid 11) := box17503_13_gram1760_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run0_eq : (box17503_13_gram1758_right.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a093a853a851a8918484a1a381a081a941)) = box17503_13_gram1760_run0 := by decide +kernel

private def box17503_13_gram1760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1760_run0.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a0))).map Grid.toRows)
private def box17503_13_gram1760_run8 : Option (Grid 11) := box17503_13_gram1760_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run8_eq : (box17503_13_gram1760_run0.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a0)) = box17503_13_gram1760_run8 := by decide +kernel

private def box17503_13_gram1760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1760_run8.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8))).map Grid.toRows)
private def box17503_13_gram1760_run16 : Option (Grid 11) := box17503_13_gram1760_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run16_eq : (box17503_13_gram1760_run8.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8)) = box17503_13_gram1760_run16 := by decide +kernel

private def box17503_13_gram1760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1760_run16.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a0))).map Grid.toRows)
private def box17503_13_gram1760_run24 : Option (Grid 11) := box17503_13_gram1760_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run24_eq : (box17503_13_gram1760_run16.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a0)) = box17503_13_gram1760_run24 := by decide +kernel

private def box17503_13_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1760_run24.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a2877296))).map Grid.toRows)
private def box17503_13_gram1760_run32 : Option (Grid 11) := box17503_13_gram1760_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run32_eq : (box17503_13_gram1760_run24.bind (run row17503Orientation.signs 8 0x934242a1a27193212130321021a94298a2877296)) = box17503_13_gram1760_run32 := by decide +kernel

private def box17503_13_gram1760_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1760_run32.bind (run row17503Orientation.signs 2 0x934242a1))).map Grid.toRows)
private def box17503_13_gram1760_run40 : Option (Grid 11) := box17503_13_gram1760_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1760_run40_eq : (box17503_13_gram1760_run32.bind (run row17503Orientation.signs 2 0x934242a1)) = box17503_13_gram1760_run40 := by decide +kernel

private theorem box17503_13_gram1760_run : box17503_13_gram1758_right.bind (run row17503Orientation.signs 42 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a093a853a851a8918484a1a381a081a941) = box17503_13_gram1760_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a093a853a851a8918484a1a381a081a941 box17503_13_gram1760_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a0 box17503_13_gram1760_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8 box17503_13_gram1760_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a0 box17503_13_gram1760_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x934242a1a27193212130321021a94298a2877296 box17503_13_gram1760_run32_eq (box17503_13_gram1760_run40_eq)))))

def box17503_13_gram1760 : Tree 11 := .close 42 0x934242a1a27193212130321021a94298a28772969276a285928572859543a94182a021a097a893a8a28591834251a94182a093a8a285918397a175a154a14381a94182a093a853a851a8918484a1a381a081a941
private theorem box17503_13_gram1760_checked : box17503_13_gram1760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1758_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1760_run (by decide +kernel)

def box17503_13_gram1758 : Tree 11 := .split 16 0x918393a8a9419183938191839381a251904151a89184918387a184a1a3818031 1 10 (107402298732381) box17503_13_gram1759 box17503_13_gram1760
private theorem box17503_13_gram1758_checked : box17503_13_gram1758.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1757_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1758_run box17503_13_gram1758_left_eq box17503_13_gram1758_right_eq box17503_13_gram1759_checked box17503_13_gram1760_checked

private def box17503_13_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1757_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381903191a89384918484a1a38143818031))).map Grid.toRows)
private def box17503_13_gram1761_run0 : Option (Grid 11) := box17503_13_gram1761_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1761_run0_eq : (box17503_13_gram1757_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381903191a89384918484a1a38143818031)) = box17503_13_gram1761_run0 := by decide +kernel

private def box17503_13_gram1761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1761_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381))).map Grid.toRows)
private def box17503_13_gram1761_run8 : Option (Grid 11) := box17503_13_gram1761_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1761_run8_eq : (box17503_13_gram1761_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381)) = box17503_13_gram1761_run8 := by decide +kernel

private def box17503_13_gram1761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1761_run8.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_13_gram1761_run16 : Option (Grid 11) := box17503_13_gram1761_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1761_run16_eq : (box17503_13_gram1761_run8.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419183)) = box17503_13_gram1761_run16 := by decide +kernel

private def box17503_13_gram1761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1761_run16.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_13_gram1761_run24 : Option (Grid 11) := box17503_13_gram1761_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1761_run24_eq : (box17503_13_gram1761_run16.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_13_gram1761_run24 := by decide +kernel

private theorem box17503_13_gram1761_run : box17503_13_gram1757_right.bind (run row17503Orientation.signs 26 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381903191a89384918484a1a38143818031) = box17503_13_gram1761_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381903191a89384918484a1a38143818031 box17503_13_gram1761_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381 box17503_13_gram1761_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a8a941918393a8a9419183 box17503_13_gram1761_run16_eq (box17503_13_gram1761_run24_eq)))

private def box17503_13_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1761_run24 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1761_left : Option (Grid 11) := box17503_13_gram1761_leftRows.map Grid.ofRows
private theorem box17503_13_gram1761_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1761_run24 0 0 1 10 (107402298732381) false = box17503_13_gram1761_left := by decide +kernel

private def box17503_13_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1761_run24 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1761_right : Option (Grid 11) := box17503_13_gram1761_rightRows.map Grid.ofRows
private theorem box17503_13_gram1761_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1761_run24 0 0 1 10 (107402298732381) true = box17503_13_gram1761_right := by decide +kernel

private def box17503_13_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1761_left.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8918497a187a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1762_run0 : Option (Grid 11) := box17503_13_gram1762_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run0_eq : (box17503_13_gram1761_left.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8918497a187a184a140a1a381a081a941)) = box17503_13_gram1762_run0 := by decide +kernel

private def box17503_13_gram1762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run0.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram1762_run8 : Option (Grid 11) := box17503_13_gram1762_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run8_eq : (box17503_13_gram1762_run0.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8)) = box17503_13_gram1762_run8 := by decide +kernel

private def box17503_13_gram1762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run8.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a1))).map Grid.toRows)
private def box17503_13_gram1762_run16 : Option (Grid 11) := box17503_13_gram1762_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run16_eq : (box17503_13_gram1762_run8.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a1)) = box17503_13_gram1762_run16 := by decide +kernel

private def box17503_13_gram1762_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run16.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8))).map Grid.toRows)
private def box17503_13_gram1762_run24 : Option (Grid 11) := box17503_13_gram1762_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run24_eq : (box17503_13_gram1762_run16.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8)) = box17503_13_gram1762_run24 := by decide +kernel

private def box17503_13_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run24.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a941))).map Grid.toRows)
private def box17503_13_gram1762_run32 : Option (Grid 11) := box17503_13_gram1762_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run32_eq : (box17503_13_gram1762_run24.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a941)) = box17503_13_gram1762_run32 := by decide +kernel

private def box17503_13_gram1762_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run32.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941))).map Grid.toRows)
private def box17503_13_gram1762_run40 : Option (Grid 11) := box17503_13_gram1762_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run40_eq : (box17503_13_gram1762_run32.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941)) = box17503_13_gram1762_run40 := by decide +kernel

private def box17503_13_gram1762_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run40.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052))).map Grid.toRows)
private def box17503_13_gram1762_run48 : Option (Grid 11) := box17503_13_gram1762_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run48_eq : (box17503_13_gram1762_run40.bind (run row17503Orientation.signs 8 0x8094905295a892769543a941a98097a893a891839052)) = box17503_13_gram1762_run48 := by decide +kernel

private def box17503_13_gram1762_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1762_run48.bind (run row17503Orientation.signs 3 0x8094905295a8))).map Grid.toRows)
private def box17503_13_gram1762_run56 : Option (Grid 11) := box17503_13_gram1762_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1762_run56_eq : (box17503_13_gram1762_run48.bind (run row17503Orientation.signs 3 0x8094905295a8)) = box17503_13_gram1762_run56 := by decide +kernel

private theorem box17503_13_gram1762_run : box17503_13_gram1761_left.bind (run row17503Orientation.signs 59 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8918497a187a184a140a1a381a081a941) = box17503_13_gram1762_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8918497a187a184a140a1a381a081a941 box17503_13_gram1762_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8 box17503_13_gram1762_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a1 box17503_13_gram1762_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8 box17503_13_gram1762_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a941 box17503_13_gram1762_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941 box17503_13_gram1762_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905295a892769543a941a98097a893a891839052 box17503_13_gram1762_run48_eq (box17503_13_gram1762_run56_eq)))))))

def box17503_13_gram1762 : Tree 11 := .close 59 0x8094905295a892769543a941a98097a893a891839052a941a98093a89276918395439052a941a98097a893a89276918395439052a94197a893a8927691839543a94197a893a8918392a17251a94193a8918375a154a14381a251a941215093a853a851a850a8918497a187a184a140a1a381a081a941
private theorem box17503_13_gram1762_checked : box17503_13_gram1762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1761_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1762_run (by decide +kernel)

private def box17503_13_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1761_right.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a853a851a850a8918484a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1763_run0 : Option (Grid 11) := box17503_13_gram1763_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1763_run0_eq : (box17503_13_gram1761_right.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a853a851a850a8918484a1a381a081a941)) = box17503_13_gram1763_run0 := by decide +kernel

private def box17503_13_gram1763_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1763_run0.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a8))).map Grid.toRows)
private def box17503_13_gram1763_run8 : Option (Grid 11) := box17503_13_gram1763_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1763_run8_eq : (box17503_13_gram1763_run0.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a8)) = box17503_13_gram1763_run8 := by decide +kernel

private def box17503_13_gram1763_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1763_run8.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183))).map Grid.toRows)
private def box17503_13_gram1763_run16 : Option (Grid 11) := box17503_13_gram1763_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1763_run16_eq : (box17503_13_gram1763_run8.bind (run row17503Orientation.signs 8 0x97a895a893a89183a94193a89183a94193a89183)) = box17503_13_gram1763_run16 := by decide +kernel

private def box17503_13_gram1763_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1763_run16.bind (run row17503Orientation.signs 2 0x97a895a8))).map Grid.toRows)
private def box17503_13_gram1763_run24 : Option (Grid 11) := box17503_13_gram1763_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1763_run24_eq : (box17503_13_gram1763_run16.bind (run row17503Orientation.signs 2 0x97a895a8)) = box17503_13_gram1763_run24 := by decide +kernel

private theorem box17503_13_gram1763_run : box17503_13_gram1761_right.bind (run row17503Orientation.signs 26 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a853a851a850a8918484a1a381a081a941) = box17503_13_gram1763_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a853a851a850a8918484a1a381a081a941 box17503_13_gram1763_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a8 box17503_13_gram1763_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x97a895a893a89183a94193a89183a94193a89183 box17503_13_gram1763_run16_eq (box17503_13_gram1763_run24_eq)))

private def box17503_13_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1763_run24 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1763_left : Option (Grid 11) := box17503_13_gram1763_leftRows.map Grid.ofRows
private theorem box17503_13_gram1763_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1763_run24 0 0 8 10 (-45513267984447) false = box17503_13_gram1763_left := by decide +kernel

private def box17503_13_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1763_run24 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1763_right : Option (Grid 11) := box17503_13_gram1763_rightRows.map Grid.ofRows
private theorem box17503_13_gram1763_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1763_run24 0 0 8 10 (-45513267984447) true = box17503_13_gram1763_right := by decide +kernel

private def box17503_13_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1763_left.bind (run row17503Orientation.signs 8 0x512021a99276a2517251a941215097a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram1764_run0 : Option (Grid 11) := box17503_13_gram1764_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1764_run0_eq : (box17503_13_gram1763_left.bind (run row17503Orientation.signs 8 0x512021a99276a2517251a941215097a851a850a8918484a1a081)) = box17503_13_gram1764_run0 := by decide +kernel

private def box17503_13_gram1764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1764_run0.bind (run row17503Orientation.signs 5 0x512021a99276a2517251))).map Grid.toRows)
private def box17503_13_gram1764_run8 : Option (Grid 11) := box17503_13_gram1764_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1764_run8_eq : (box17503_13_gram1764_run0.bind (run row17503Orientation.signs 5 0x512021a99276a2517251)) = box17503_13_gram1764_run8 := by decide +kernel

private theorem box17503_13_gram1764_run : box17503_13_gram1763_left.bind (run row17503Orientation.signs 13 0x512021a99276a2517251a941215097a851a850a8918484a1a081) = box17503_13_gram1764_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x512021a99276a2517251a941215097a851a850a8918484a1a081 box17503_13_gram1764_run0_eq (box17503_13_gram1764_run8_eq)

def box17503_13_gram1764 : Tree 11 := .close 13 0x512021a99276a2517251a941215097a851a850a8918484a1a081
private theorem box17503_13_gram1764_checked : box17503_13_gram1764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1763_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1764_run (by decide +kernel)

private def box17503_13_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1763_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a8729692859184918387a184a1a381a081a94182a0))).map Grid.toRows)
private def box17503_13_gram1765_run0 : Option (Grid 11) := box17503_13_gram1765_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1765_run0_eq : (box17503_13_gram1763_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a8729692859184918387a184a1a381a081a94182a0)) = box17503_13_gram1765_run0 := by decide +kernel

private def box17503_13_gram1765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1765_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a872969285))).map Grid.toRows)
private def box17503_13_gram1765_run8 : Option (Grid 11) := box17503_13_gram1765_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1765_run8_eq : (box17503_13_gram1765_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a872969285)) = box17503_13_gram1765_run8 := by decide +kernel

private def box17503_13_gram1765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1765_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a251))).map Grid.toRows)
private def box17503_13_gram1765_run16 : Option (Grid 11) := box17503_13_gram1765_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1765_run16_eq : (box17503_13_gram1765_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a721a77296927692a1a271a251)) = box17503_13_gram1765_run16 := by decide +kernel

private def box17503_13_gram1765_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1765_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_13_gram1765_run24 : Option (Grid 11) := box17503_13_gram1765_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1765_run24_eq : (box17503_13_gram1765_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_13_gram1765_run24 := by decide +kernel

private theorem box17503_13_gram1765_run : box17503_13_gram1763_right.bind (run row17503Orientation.signs 28 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a8729692859184918387a184a1a381a081a94182a0) = box17503_13_gram1765_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a8729692859184918387a184a1a381a081a94182a0 box17503_13_gram1765_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a872969285 box17503_13_gram1765_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8a29882a721a77296927692a1a271a251 box17503_13_gram1765_run16_eq (box17503_13_gram1765_run24_eq)))

def box17503_13_gram1765 : Tree 11 := .close 28 0x321032a921a993a8a29882a721a77296927692a1a271a2517251a941215097a851a850a8729692859184918387a184a1a381a081a94182a0
private theorem box17503_13_gram1765_checked : box17503_13_gram1765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1763_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1765_run (by decide +kernel)

def box17503_13_gram1763 : Tree 11 := .split 26 0x97a895a893a89183a94193a89183a94193a89183954375a154a14381a251a941215093a853a851a850a8918484a1a381a081a941 8 10 (-45513267984447) box17503_13_gram1764 box17503_13_gram1765
private theorem box17503_13_gram1763_checked : box17503_13_gram1763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1761_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1763_run box17503_13_gram1763_left_eq box17503_13_gram1763_right_eq box17503_13_gram1764_checked box17503_13_gram1765_checked

def box17503_13_gram1761 : Tree 11 := .split 26 0x918393a8a941918393a8a941918393a8a941918393a8a941918393a89381a94191839381903191a89384918484a1a38143818031 1 10 (107402298732381) box17503_13_gram1762 box17503_13_gram1763
private theorem box17503_13_gram1761_checked : box17503_13_gram1761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1757_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1761_run box17503_13_gram1761_left_eq box17503_13_gram1761_right_eq box17503_13_gram1762_checked box17503_13_gram1763_checked

def box17503_13_gram1757 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (188213684013902) box17503_13_gram1758 box17503_13_gram1761
private theorem box17503_13_gram1757_checked : box17503_13_gram1757.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1756_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1757_run box17503_13_gram1757_left_eq box17503_13_gram1757_right_eq box17503_13_gram1758_checked box17503_13_gram1761_checked

private def box17503_13_gram1766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1756_right.bind (run row17503Orientation.signs 4 0x745154a151a851a4))).map Grid.toRows)
private def box17503_13_gram1766_run0 : Option (Grid 11) := box17503_13_gram1766_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1766_run0_eq : (box17503_13_gram1756_right.bind (run row17503Orientation.signs 4 0x745154a151a851a4)) = box17503_13_gram1766_run0 := by decide +kernel

private theorem box17503_13_gram1766_run : box17503_13_gram1756_right.bind (run row17503Orientation.signs 4 0x745154a151a851a4) = box17503_13_gram1766_run0 :=
  box17503_13_gram1766_run0_eq

private def box17503_13_gram1766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1766_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1766_left : Option (Grid 11) := box17503_13_gram1766_leftRows.map Grid.ofRows
private theorem box17503_13_gram1766_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1766_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1766_left := by decide +kernel

private def box17503_13_gram1766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1766_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1766_right : Option (Grid 11) := box17503_13_gram1766_rightRows.map Grid.ofRows
private theorem box17503_13_gram1766_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1766_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1766_right := by decide +kernel

private def box17503_13_gram1767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1766_left.bind (run row17503Orientation.signs 8 0x918393a8a94191839381903151a8918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1767_run0 : Option (Grid 11) := box17503_13_gram1767_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1767_run0_eq : (box17503_13_gram1766_left.bind (run row17503Orientation.signs 8 0x918393a8a94191839381903151a8918487a3918384a1a38193818031)) = box17503_13_gram1767_run0 := by decide +kernel

private def box17503_13_gram1767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1767_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393819031))).map Grid.toRows)
private def box17503_13_gram1767_run8 : Option (Grid 11) := box17503_13_gram1767_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1767_run8_eq : (box17503_13_gram1767_run0.bind (run row17503Orientation.signs 6 0x918393a8a941918393819031)) = box17503_13_gram1767_run8 := by decide +kernel

private theorem box17503_13_gram1767_run : box17503_13_gram1766_left.bind (run row17503Orientation.signs 14 0x918393a8a94191839381903151a8918487a3918384a1a38193818031) = box17503_13_gram1767_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x918393a8a94191839381903151a8918487a3918384a1a38193818031 box17503_13_gram1767_run0_eq (box17503_13_gram1767_run8_eq)

private def box17503_13_gram1767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1767_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1767_left : Option (Grid 11) := box17503_13_gram1767_leftRows.map Grid.ofRows
private theorem box17503_13_gram1767_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1767_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1767_left := by decide +kernel

private def box17503_13_gram1767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1767_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1767_right : Option (Grid 11) := box17503_13_gram1767_rightRows.map Grid.ofRows
private theorem box17503_13_gram1767_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1767_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1767_right := by decide +kernel

private def box17503_13_gram1768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1767_left.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8918487a184a174a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1768_run0 : Option (Grid 11) := box17503_13_gram1768_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run0_eq : (box17503_13_gram1767_left.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8918487a184a174a1a381a081a251a941)) = box17503_13_gram1768_run0 := by decide +kernel

private def box17503_13_gram1768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1768_run0.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram1768_run8 : Option (Grid 11) := box17503_13_gram1768_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run8_eq : (box17503_13_gram1768_run0.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8)) = box17503_13_gram1768_run8 := by decide +kernel

private def box17503_13_gram1768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1768_run8.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a1))).map Grid.toRows)
private def box17503_13_gram1768_run16 : Option (Grid 11) := box17503_13_gram1768_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run16_eq : (box17503_13_gram1768_run8.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a1)) = box17503_13_gram1768_run16 := by decide +kernel

private def box17503_13_gram1768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1768_run16.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a8))).map Grid.toRows)
private def box17503_13_gram1768_run24 : Option (Grid 11) := box17503_13_gram1768_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run24_eq : (box17503_13_gram1768_run16.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a8)) = box17503_13_gram1768_run24 := by decide +kernel

private def box17503_13_gram1768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1768_run24.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a07296))).map Grid.toRows)
private def box17503_13_gram1768_run32 : Option (Grid 11) := box17503_13_gram1768_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run32_eq : (box17503_13_gram1768_run24.bind (run row17503Orientation.signs 8 0x4210409842a7219772969276a2859285976290527251425182a021a07296)) = box17503_13_gram1768_run32 := by decide +kernel

private def box17503_13_gram1768_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1768_run32.bind (run row17503Orientation.signs 7 0x4210409842a7219772969276a285))).map Grid.toRows)
private def box17503_13_gram1768_run40 : Option (Grid 11) := box17503_13_gram1768_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1768_run40_eq : (box17503_13_gram1768_run32.bind (run row17503Orientation.signs 7 0x4210409842a7219772969276a285)) = box17503_13_gram1768_run40 := by decide +kernel

private theorem box17503_13_gram1768_run : box17503_13_gram1767_left.bind (run row17503Orientation.signs 47 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8918487a184a174a1a381a081a251a941) = box17503_13_gram1768_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8918487a184a174a1a381a081a251a941 box17503_13_gram1768_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8 box17503_13_gram1768_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a1 box17503_13_gram1768_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a8 box17503_13_gram1768_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x4210409842a7219772969276a2859285976290527251425182a021a07296 box17503_13_gram1768_run32_eq (box17503_13_gram1768_run40_eq)))))

def box17503_13_gram1768 : Tree 11 := .close 47 0x4210409842a7219772969276a2859285976290527251425182a021a072969276a28592859543725182a021a097a893a8a285a94182a0a285918397a175a154a14381a94182a093a853a851a850a8918487a184a174a1a381a081a251a941
private theorem box17503_13_gram1768_checked : box17503_13_gram1768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1767_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1768_run (by decide +kernel)

private def box17503_13_gram1769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1767_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a851a850a8918484a174a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1769_run0 : Option (Grid 11) := box17503_13_gram1769_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run0_eq : (box17503_13_gram1767_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a851a850a8918484a174a1a381a081a941)) = box17503_13_gram1769_run0 := by decide +kernel

private def box17503_13_gram1769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a8))).map Grid.toRows)
private def box17503_13_gram1769_run8 : Option (Grid 11) := box17503_13_gram1769_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run8_eq : (box17503_13_gram1769_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a8)) = box17503_13_gram1769_run8 := by decide +kernel

private def box17503_13_gram1769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a89183))).map Grid.toRows)
private def box17503_13_gram1769_run16 : Option (Grid 11) := box17503_13_gram1769_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run16_eq : (box17503_13_gram1769_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a89183)) = box17503_13_gram1769_run16 := by decide +kernel

private def box17503_13_gram1769_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a0))).map Grid.toRows)
private def box17503_13_gram1769_run24 : Option (Grid 11) := box17503_13_gram1769_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run24_eq : (box17503_13_gram1769_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a0)) = box17503_13_gram1769_run24 := by decide +kernel

private def box17503_13_gram1769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a0))).map Grid.toRows)
private def box17503_13_gram1769_run32 : Option (Grid 11) := box17503_13_gram1769_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run32_eq : (box17503_13_gram1769_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a0)) = box17503_13_gram1769_run32 := by decide +kernel

private def box17503_13_gram1769_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762))).map Grid.toRows)
private def box17503_13_gram1769_run40 : Option (Grid 11) := box17503_13_gram1769_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run40_eq : (box17503_13_gram1769_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762)) = box17503_13_gram1769_run40 := by decide +kernel

private def box17503_13_gram1769_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762))).map Grid.toRows)
private def box17503_13_gram1769_run48 : Option (Grid 11) := box17503_13_gram1769_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run48_eq : (box17503_13_gram1769_run40.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49762)) = box17503_13_gram1769_run48 := by decide +kernel

private def box17503_13_gram1769_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1769_run48.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_13_gram1769_run56 : Option (Grid 11) := box17503_13_gram1769_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1769_run56_eq : (box17503_13_gram1769_run48.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_13_gram1769_run56 := by decide +kernel

private theorem box17503_13_gram1769_run : box17503_13_gram1767_right.bind (run row17503Orientation.signs 57 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a851a850a8918484a174a1a381a081a941) = box17503_13_gram1769_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a851a850a8918484a174a1a381a081a941 box17503_13_gram1769_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a8 box17503_13_gram1769_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a89183 box17503_13_gram1769_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a0 box17503_13_gram1769_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a0 box17503_13_gram1769_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762 box17503_13_gram1769_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285928597a491a49762 box17503_13_gram1769_run48_eq (box17503_13_gram1769_run56_eq)))))))

def box17503_13_gram1769 : Tree 11 := .close 57 0x21a7219772969276a285928597a491a49762725182a021a0a9807296a28592859762905282a095a87296a2859285a94182a095a8a2859183954397a17251a94182a021a093a8a2859183a94182a093a8918375a154a14381a251a941215093a853a851a850a8918484a174a1a381a081a941
private theorem box17503_13_gram1769_checked : box17503_13_gram1769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1767_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1769_run (by decide +kernel)

def box17503_13_gram1767 : Tree 11 := .split 14 0x918393a8a94191839381903151a8918487a3918384a1a38193818031 1 10 (119780104881968) box17503_13_gram1768 box17503_13_gram1769
private theorem box17503_13_gram1767_checked : box17503_13_gram1767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1766_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1767_run box17503_13_gram1767_left_eq box17503_13_gram1767_right_eq box17503_13_gram1768_checked box17503_13_gram1769_checked

private def box17503_13_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1766_right.bind (run row17503Orientation.signs 8 0x87a575a19381903191a89384918484a143818031))).map Grid.toRows)
private def box17503_13_gram1770_run0 : Option (Grid 11) := box17503_13_gram1770_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1770_run0_eq : (box17503_13_gram1766_right.bind (run row17503Orientation.signs 8 0x87a575a19381903191a89384918484a143818031)) = box17503_13_gram1770_run0 := by decide +kernel

private def box17503_13_gram1770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1770_run0.bind (run row17503Orientation.signs 2 0x87a575a1))).map Grid.toRows)
private def box17503_13_gram1770_run8 : Option (Grid 11) := box17503_13_gram1770_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1770_run8_eq : (box17503_13_gram1770_run0.bind (run row17503Orientation.signs 2 0x87a575a1)) = box17503_13_gram1770_run8 := by decide +kernel

private theorem box17503_13_gram1770_run : box17503_13_gram1766_right.bind (run row17503Orientation.signs 10 0x87a575a19381903191a89384918484a143818031) = box17503_13_gram1770_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a575a19381903191a89384918484a143818031 box17503_13_gram1770_run0_eq (box17503_13_gram1770_run8_eq)

private def box17503_13_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1770_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1770_left : Option (Grid 11) := box17503_13_gram1770_leftRows.map Grid.ofRows
private theorem box17503_13_gram1770_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1770_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1770_left := by decide +kernel

private def box17503_13_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1770_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1770_right : Option (Grid 11) := box17503_13_gram1770_rightRows.map Grid.ofRows
private theorem box17503_13_gram1770_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1770_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1770_right := by decide +kernel

private def box17503_13_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1770_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a184a1a381a941))).map Grid.toRows)
private def box17503_13_gram1771_run0 : Option (Grid 11) := box17503_13_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1771_run0_eq : (box17503_13_gram1770_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a184a1a381a941)) = box17503_13_gram1771_run0 := by decide +kernel

private def box17503_13_gram1771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1771_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954375a154a14381))).map Grid.toRows)
private def box17503_13_gram1771_run8 : Option (Grid 11) := box17503_13_gram1771_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1771_run8_eq : (box17503_13_gram1771_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954375a154a14381)) = box17503_13_gram1771_run8 := by decide +kernel

private def box17503_13_gram1771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1771_run8.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_13_gram1771_run16 : Option (Grid 11) := box17503_13_gram1771_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1771_run16_eq : (box17503_13_gram1771_run8.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_13_gram1771_run16 := by decide +kernel

private theorem box17503_13_gram1771_run : box17503_13_gram1770_left.bind (run row17503Orientation.signs 19 0x918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a184a1a381a941) = box17503_13_gram1771_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a184a1a381a941 box17503_13_gram1771_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x918393a8a941918393a8a9419183954375a154a14381 box17503_13_gram1771_run8_eq (box17503_13_gram1771_run16_eq))

private def box17503_13_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1771_run16 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1771_left : Option (Grid 11) := box17503_13_gram1771_leftRows.map Grid.ofRows
private theorem box17503_13_gram1771_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1771_run16 0 0 8 10 (-45513267984447) false = box17503_13_gram1771_left := by decide +kernel

private def box17503_13_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1771_run16 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1771_right : Option (Grid 11) := box17503_13_gram1771_rightRows.map Grid.ofRows
private theorem box17503_13_gram1771_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1771_run16 0 0 8 10 (-45513267984447) true = box17503_13_gram1771_right := by decide +kernel

private def box17503_13_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1771_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a895a893a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_13_gram1772_run0 : Option (Grid 11) := box17503_13_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1772_run0_eq : (box17503_13_gram1771_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a895a893a851a850a8918484a1a081a941)) = box17503_13_gram1772_run0 := by decide +kernel

private def box17503_13_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1772_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_13_gram1772_run8 : Option (Grid 11) := box17503_13_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1772_run8_eq : (box17503_13_gram1772_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a8)) = box17503_13_gram1772_run8 := by decide +kernel

private def box17503_13_gram1772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1772_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a840989276))).map Grid.toRows)
private def box17503_13_gram1772_run16 : Option (Grid 11) := box17503_13_gram1772_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1772_run16_eq : (box17503_13_gram1772_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a941a04121a095a840989276)) = box17503_13_gram1772_run16 := by decide +kernel

private def box17503_13_gram1772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1772_run16.bind (run row17503Orientation.signs 3 0x905292a190a1))).map Grid.toRows)
private def box17503_13_gram1772_run24 : Option (Grid 11) := box17503_13_gram1772_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1772_run24_eq : (box17503_13_gram1772_run16.bind (run row17503Orientation.signs 3 0x905292a190a1)) = box17503_13_gram1772_run24 := by decide +kernel

private theorem box17503_13_gram1772_run : box17503_13_gram1771_left.bind (run row17503Orientation.signs 27 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a895a893a851a850a8918484a1a081a941) = box17503_13_gram1772_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a895a893a851a850a8918484a1a081a941 box17503_13_gram1772_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a8 box17503_13_gram1772_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a190a150a1a251a941a04121a095a840989276 box17503_13_gram1772_run16_eq (box17503_13_gram1772_run24_eq)))

def box17503_13_gram1772 : Tree 11 := .close 27 0x905292a190a150a1a251a941a04121a095a8409892769183905292a1a2517251a941215097a895a893a851a850a8918484a1a081a941
private theorem box17503_13_gram1772_checked : box17503_13_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1771_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1772_run (by decide +kernel)

private def box17503_13_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1771_right.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a850a8918487a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1773_run0 : Option (Grid 11) := box17503_13_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1773_run0_eq : (box17503_13_gram1771_right.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a850a8918487a184a140a1a381a081a941)) = box17503_13_gram1773_run0 := by decide +kernel

private def box17503_13_gram1773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1773_run0.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a8))).map Grid.toRows)
private def box17503_13_gram1773_run8 : Option (Grid 11) := box17503_13_gram1773_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1773_run8_eq : (box17503_13_gram1773_run0.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a8)) = box17503_13_gram1773_run8 := by decide +kernel

private def box17503_13_gram1773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1773_run8.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1))).map Grid.toRows)
private def box17503_13_gram1773_run16 : Option (Grid 11) := box17503_13_gram1773_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1773_run16_eq : (box17503_13_gram1773_run8.bind (run row17503Orientation.signs 8 0x934242514380324021404310421021a993a840989276905254a192a1)) = box17503_13_gram1773_run16 := by decide +kernel

private def box17503_13_gram1773_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1773_run16.bind (run row17503Orientation.signs 6 0x934242514380324021404310))).map Grid.toRows)
private def box17503_13_gram1773_run24 : Option (Grid 11) := box17503_13_gram1773_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1773_run24_eq : (box17503_13_gram1773_run16.bind (run row17503Orientation.signs 6 0x934242514380324021404310)) = box17503_13_gram1773_run24 := by decide +kernel

private theorem box17503_13_gram1773_run : box17503_13_gram1771_right.bind (run row17503Orientation.signs 30 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a850a8918487a184a140a1a381a081a941) = box17503_13_gram1773_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a850a8918487a184a140a1a381a081a941 box17503_13_gram1773_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a8 box17503_13_gram1773_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x934242514380324021404310421021a993a840989276905254a192a1 box17503_13_gram1773_run16_eq (box17503_13_gram1773_run24_eq)))

def box17503_13_gram1773 : Tree 11 := .close 30 0x934242514380324021404310421021a993a840989276905254a192a1a25172514251a941215097a895a851a850a8918487a184a140a1a381a081a941
private theorem box17503_13_gram1773_checked : box17503_13_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1771_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1773_run (by decide +kernel)

def box17503_13_gram1771 : Tree 11 := .split 19 0x918393a8a941918393a8a9419183954375a154a1438193a853a851a8918487a184a1a381a941 8 10 (-45513267984447) box17503_13_gram1772 box17503_13_gram1773
private theorem box17503_13_gram1771_checked : box17503_13_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1770_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1771_run box17503_13_gram1771_left_eq box17503_13_gram1771_right_eq box17503_13_gram1772_checked box17503_13_gram1773_checked

private def box17503_13_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1770_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954354a1438193a853a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_13_gram1774_run0 : Option (Grid 11) := box17503_13_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1774_run0_eq : (box17503_13_gram1770_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954354a1438193a853a851a8918484a1a381a941)) = box17503_13_gram1774_run0 := by decide +kernel

private def box17503_13_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1774_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954354a1))).map Grid.toRows)
private def box17503_13_gram1774_run8 : Option (Grid 11) := box17503_13_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1774_run8_eq : (box17503_13_gram1774_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9419183954354a1)) = box17503_13_gram1774_run8 := by decide +kernel

private def box17503_13_gram1774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1774_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_13_gram1774_run16 : Option (Grid 11) := box17503_13_gram1774_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1774_run16_eq : (box17503_13_gram1774_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_13_gram1774_run16 := by decide +kernel

private theorem box17503_13_gram1774_run : box17503_13_gram1770_right.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a9419183954354a1438193a853a851a8918484a1a381a941) = box17503_13_gram1774_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a9419183954354a1438193a853a851a8918484a1a381a941 box17503_13_gram1774_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a9419183954354a1 box17503_13_gram1774_run8_eq (box17503_13_gram1774_run16_eq))

private def box17503_13_gram1774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1774_run16 0 0 8 10 (-45513267984447) false).map Grid.toRows)
private def box17503_13_gram1774_left : Option (Grid 11) := box17503_13_gram1774_leftRows.map Grid.ofRows
private theorem box17503_13_gram1774_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1774_run16 0 0 8 10 (-45513267984447) false = box17503_13_gram1774_left := by decide +kernel

private def box17503_13_gram1774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1774_run16 0 0 8 10 (-45513267984447) true).map Grid.toRows)
private def box17503_13_gram1774_right : Option (Grid 11) := box17503_13_gram1774_rightRows.map Grid.ofRows
private theorem box17503_13_gram1774_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1774_run16 0 0 8 10 (-45513267984447) true = box17503_13_gram1774_right := by decide +kernel

private def box17503_13_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1774_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a850a8918487a3a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1775_run0 : Option (Grid 11) := box17503_13_gram1775_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run0_eq : (box17503_13_gram1774_left.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a850a8918487a3a94384a140a1a381a081)) = box17503_13_gram1775_run0 := by decide +kernel

private def box17503_13_gram1775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a8))).map Grid.toRows)
private def box17503_13_gram1775_run8 : Option (Grid 11) := box17503_13_gram1775_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run8_eq : (box17503_13_gram1775_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a8)) = box17503_13_gram1775_run8 := by decide +kernel

private def box17503_13_gram1775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a1))).map Grid.toRows)
private def box17503_13_gram1775_run16 : Option (Grid 11) := box17503_13_gram1775_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run16_eq : (box17503_13_gram1775_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a1)) = box17503_13_gram1775_run16 := by decide +kernel

private def box17503_13_gram1775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a084909130))).map Grid.toRows)
private def box17503_13_gram1775_run24 : Option (Grid 11) := box17503_13_gram1775_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run24_eq : (box17503_13_gram1775_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a084909130)) = box17503_13_gram1775_run24 := by decide +kernel

private def box17503_13_gram1775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run24.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1))).map Grid.toRows)
private def box17503_13_gram1775_run32 : Option (Grid 11) := box17503_13_gram1775_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run32_eq : (box17503_13_gram1775_run24.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1)) = box17503_13_gram1775_run32 := by decide +kernel

private def box17503_13_gram1775_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run32.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276))).map Grid.toRows)
private def box17503_13_gram1775_run40 : Option (Grid 11) := box17503_13_gram1775_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run40_eq : (box17503_13_gram1775_run32.bind (run row17503Orientation.signs 8 0xa291a2519251a94121a0a290a980a9409140952050a840989276)) = box17503_13_gram1775_run40 := by decide +kernel

private def box17503_13_gram1775_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1775_run40.bind (run row17503Orientation.signs 5 0xa291a2519251a94121a0))).map Grid.toRows)
private def box17503_13_gram1775_run48 : Option (Grid 11) := box17503_13_gram1775_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1775_run48_eq : (box17503_13_gram1775_run40.bind (run row17503Orientation.signs 5 0xa291a2519251a94121a0)) = box17503_13_gram1775_run48 := by decide +kernel

private theorem box17503_13_gram1775_run : box17503_13_gram1774_left.bind (run row17503Orientation.signs 53 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a850a8918487a3a94384a140a1a381a081) = box17503_13_gram1775_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a850a8918487a3a94384a140a1a381a081 box17503_13_gram1775_run0_eq (run_from_eq row17503Orientation.signs 8 37 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a8 box17503_13_gram1775_run8_eq (run_from_eq row17503Orientation.signs 8 29 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a1 box17503_13_gram1775_run16_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a084909130 box17503_13_gram1775_run24_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1 box17503_13_gram1775_run32_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2519251a94121a0a290a980a9409140952050a840989276 box17503_13_gram1775_run40_eq (box17503_13_gram1775_run48_eq))))))

def box17503_13_gram1775 : Tree 11 := .close 53 0xa291a2519251a94121a0a290a980a9409140952050a840989276a285928591849084905292a150a140a1a2517251a941a04182a021a08490913097a895a893a84098a9439043905275a192a14381a251a941215095a893a851a850a8918487a3a94384a140a1a381a081
private theorem box17503_13_gram1775_checked : box17503_13_gram1775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1774_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1775_run (by decide +kernel)

private def box17503_13_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1774_right.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a851a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1776_run0 : Option (Grid 11) := box17503_13_gram1776_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1776_run0_eq : (box17503_13_gram1774_right.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a851a850a8918484a140a1a381a081a941)) = box17503_13_gram1776_run0 := by decide +kernel

private def box17503_13_gram1776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1776_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a8))).map Grid.toRows)
private def box17503_13_gram1776_run8 : Option (Grid 11) := box17503_13_gram1776_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1776_run8_eq : (box17503_13_gram1776_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a8)) = box17503_13_gram1776_run8 := by decide +kernel

private def box17503_13_gram1776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1776_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043))).map Grid.toRows)
private def box17503_13_gram1776_run16 : Option (Grid 11) := box17503_13_gram1776_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1776_run16_eq : (box17503_13_gram1776_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043)) = box17503_13_gram1776_run16 := by decide +kernel

private def box17503_13_gram1776_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1776_run16.bind (run row17503Orientation.signs 7 0x5043509292a190a150a1a9419541))).map Grid.toRows)
private def box17503_13_gram1776_run24 : Option (Grid 11) := box17503_13_gram1776_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1776_run24_eq : (box17503_13_gram1776_run16.bind (run row17503Orientation.signs 7 0x5043509292a190a150a1a9419541)) = box17503_13_gram1776_run24 := by decide +kernel

private theorem box17503_13_gram1776_run : box17503_13_gram1774_right.bind (run row17503Orientation.signs 31 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a851a850a8918484a140a1a381a081a941) = box17503_13_gram1776_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a851a850a8918484a140a1a381a081a941 box17503_13_gram1776_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a8 box17503_13_gram1776_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043 box17503_13_gram1776_run16_eq (box17503_13_gram1776_run24_eq)))

def box17503_13_gram1776 : Tree 11 := .close 31 0x5043509292a190a150a1a9419541a04121a0a98091409130431040989043905254a192a1a251215095a893a853a851a850a8918484a140a1a381a081a941
private theorem box17503_13_gram1776_checked : box17503_13_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1774_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1776_run (by decide +kernel)

def box17503_13_gram1774 : Tree 11 := .split 17 0x918393a8a941918393a8a9419183954354a1438193a853a851a8918484a1a381a941 8 10 (-45513267984447) box17503_13_gram1775 box17503_13_gram1776
private theorem box17503_13_gram1774_checked : box17503_13_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1770_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1774_run box17503_13_gram1774_left_eq box17503_13_gram1774_right_eq box17503_13_gram1775_checked box17503_13_gram1776_checked

def box17503_13_gram1770 : Tree 11 := .split 10 0x87a575a19381903191a89384918484a143818031 1 10 (119780104881968) box17503_13_gram1771 box17503_13_gram1774
private theorem box17503_13_gram1770_checked : box17503_13_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1766_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1770_run box17503_13_gram1770_left_eq box17503_13_gram1770_right_eq box17503_13_gram1771_checked box17503_13_gram1774_checked

def box17503_13_gram1766 : Tree 11 := .split 4 0x745154a151a851a4 1 8 (188213684013902) box17503_13_gram1767 box17503_13_gram1770
private theorem box17503_13_gram1766_checked : box17503_13_gram1766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1756_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1766_run box17503_13_gram1766_left_eq box17503_13_gram1766_right_eq box17503_13_gram1767_checked box17503_13_gram1770_checked

def box17503_13_gram1756 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1757 box17503_13_gram1766
theorem box17503_13_gram1756_checked : box17503_13_gram1756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1755_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1756_run box17503_13_gram1756_left_eq box17503_13_gram1756_right_eq box17503_13_gram1757_checked box17503_13_gram1766_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
