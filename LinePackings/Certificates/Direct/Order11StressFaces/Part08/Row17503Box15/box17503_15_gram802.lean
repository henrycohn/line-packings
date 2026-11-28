module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram788_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram802_run0 : Option (Grid 11) := box17503_15_gram802_run0Rows.map Grid.ofRows
private theorem box17503_15_gram802_run0_eq : (box17503_15_gram788_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram802_run0 := by decide +kernel

private theorem box17503_15_gram802_run : box17503_15_gram788_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_15_gram802_run0 :=
  box17503_15_gram802_run0_eq

private def box17503_15_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram802_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram802_left : Option (Grid 11) := box17503_15_gram802_leftRows.map Grid.ofRows
private theorem box17503_15_gram802_left_eq : splitChild? row17503Orientation.signs box17503_15_gram802_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram802_left := by decide +kernel

private def box17503_15_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram802_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram802_right : Option (Grid 11) := box17503_15_gram802_rightRows.map Grid.ofRows
private theorem box17503_15_gram802_right_eq : splitChild? row17503Orientation.signs box17503_15_gram802_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram802_right := by decide +kernel

private def box17503_15_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram802_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a195a851a8))).map Grid.toRows)
private def box17503_15_gram803_run0 : Option (Grid 11) := box17503_15_gram803_run0Rows.map Grid.ofRows
private theorem box17503_15_gram803_run0_eq : (box17503_15_gram802_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a195a851a8)) = box17503_15_gram803_run0 := by decide +kernel

private theorem box17503_15_gram803_run : box17503_15_gram802_left.bind (run row17503Orientation.signs 7 0xa087708387a187a575a195a851a8) = box17503_15_gram803_run0 :=
  box17503_15_gram803_run0_eq

private def box17503_15_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram803_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram803_left : Option (Grid 11) := box17503_15_gram803_leftRows.map Grid.ofRows
private theorem box17503_15_gram803_left_eq : splitChild? row17503Orientation.signs box17503_15_gram803_run0 0 0 1 8 (189161105121101) false = box17503_15_gram803_left := by decide +kernel

private def box17503_15_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram803_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram803_right : Option (Grid 11) := box17503_15_gram803_rightRows.map Grid.ofRows
private theorem box17503_15_gram803_right_eq : splitChild? row17503Orientation.signs box17503_15_gram803_run0 0 0 1 8 (189161105121101) true = box17503_15_gram803_right := by decide +kernel

private def box17503_15_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram803_left.bind (run row17503Orientation.signs 8 0x9183938191839381918350a8a0879381903151a870a89184918387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram804_run0 : Option (Grid 11) := box17503_15_gram804_run0Rows.map Grid.ofRows
private theorem box17503_15_gram804_run0_eq : (box17503_15_gram803_left.bind (run row17503Orientation.signs 8 0x9183938191839381918350a8a0879381903151a870a89184918387a184a1a0818031)) = box17503_15_gram804_run0 := by decide +kernel

private def box17503_15_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram804_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918350a8a08793819031))).map Grid.toRows)
private def box17503_15_gram804_run8 : Option (Grid 11) := box17503_15_gram804_run8Rows.map Grid.ofRows
private theorem box17503_15_gram804_run8_eq : (box17503_15_gram804_run0.bind (run row17503Orientation.signs 8 0x9183938191839381918350a8a08793819031)) = box17503_15_gram804_run8 := by decide +kernel

private def box17503_15_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram804_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_15_gram804_run16 : Option (Grid 11) := box17503_15_gram804_run16Rows.map Grid.ofRows
private theorem box17503_15_gram804_run16_eq : (box17503_15_gram804_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_15_gram804_run16 := by decide +kernel

private theorem box17503_15_gram804_run : box17503_15_gram803_left.bind (run row17503Orientation.signs 17 0x9183938191839381918350a8a0879381903151a870a89184918387a184a1a0818031) = box17503_15_gram804_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9183938191839381918350a8a0879381903151a870a89184918387a184a1a0818031 box17503_15_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9183938191839381918350a8a08793819031 box17503_15_gram804_run8_eq (box17503_15_gram804_run16_eq))

private def box17503_15_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram804_run16 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram804_left : Option (Grid 11) := box17503_15_gram804_leftRows.map Grid.ofRows
private theorem box17503_15_gram804_left_eq : splitChild? row17503Orientation.signs box17503_15_gram804_run16 0 0 1 10 (96727131219248) false = box17503_15_gram804_left := by decide +kernel

private def box17503_15_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram804_run16 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram804_right : Option (Grid 11) := box17503_15_gram804_rightRows.map Grid.ofRows
private theorem box17503_15_gram804_right_eq : splitChild? row17503Orientation.signs box17503_15_gram804_run16 0 0 1 10 (96727131219248) true = box17503_15_gram804_right := by decide +kernel

private def box17503_15_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram804_left.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a850a8a087918487a184a154a1a081a251))).map Grid.toRows)
private def box17503_15_gram805_run0 : Option (Grid 11) := box17503_15_gram805_run0Rows.map Grid.ofRows
private theorem box17503_15_gram805_run0_eq : (box17503_15_gram804_left.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a850a8a087918487a184a154a1a081a251)) = box17503_15_gram805_run0 := by decide +kernel

private def box17503_15_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram805_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a8))).map Grid.toRows)
private def box17503_15_gram805_run8 : Option (Grid 11) := box17503_15_gram805_run8Rows.map Grid.ofRows
private theorem box17503_15_gram805_run8_eq : (box17503_15_gram805_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a8)) = box17503_15_gram805_run8 := by decide +kernel

private def box17503_15_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram805_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a19781))).map Grid.toRows)
private def box17503_15_gram805_run16 : Option (Grid 11) := box17503_15_gram805_run16Rows.map Grid.ofRows
private theorem box17503_15_gram805_run16_eq : (box17503_15_gram805_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25132402130321021a942989276728575a192a140a19781)) = box17503_15_gram805_run16 := by decide +kernel

private def box17503_15_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram805_run16.bind (run row17503Orientation.signs 7 0x9183934242a1a251324021303210))).map Grid.toRows)
private def box17503_15_gram805_run24 : Option (Grid 11) := box17503_15_gram805_run24Rows.map Grid.ofRows
private theorem box17503_15_gram805_run24_eq : (box17503_15_gram805_run16.bind (run row17503Orientation.signs 7 0x9183934242a1a251324021303210)) = box17503_15_gram805_run24 := by decide +kernel

private theorem box17503_15_gram805_run : box17503_15_gram804_left.bind (run row17503Orientation.signs 31 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a850a8a087918487a184a154a1a081a251) = box17503_15_gram805_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a850a8a087918487a184a154a1a081a251 box17503_15_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a8 box17503_15_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a1a25132402130321021a942989276728575a192a140a19781 box17503_15_gram805_run16_eq (box17503_15_gram805_run24_eq)))

def box17503_15_gram805 : Tree 11 := .close 31 0x9183934242a1a25132402130321021a942989276728575a192a140a197814381a2514251a94182a0215071a851a850a8a087918487a184a154a1a081a251
private theorem box17503_15_gram805_checked : box17503_15_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram804_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram805_run (by decide +kernel)

private def box17503_15_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram804_right.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a193814381a25153a851a8918484a140a1a381))).map Grid.toRows)
private def box17503_15_gram806_run0 : Option (Grid 11) := box17503_15_gram806_run0Rows.map Grid.ofRows
private theorem box17503_15_gram806_run0_eq : (box17503_15_gram804_right.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a193814381a25153a851a8918484a140a1a381)) = box17503_15_gram806_run0 := by decide +kernel

private def box17503_15_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram806_run0.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a19381))).map Grid.toRows)
private def box17503_15_gram806_run8 : Option (Grid 11) := box17503_15_gram806_run8Rows.map Grid.ofRows
private theorem box17503_15_gram806_run8_eq : (box17503_15_gram806_run0.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a19381)) = box17503_15_gram806_run8 := by decide +kernel

private def box17503_15_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram806_run8.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183))).map Grid.toRows)
private def box17503_15_gram806_run16 : Option (Grid 11) := box17503_15_gram806_run16Rows.map Grid.ofRows
private theorem box17503_15_gram806_run16_eq : (box17503_15_gram806_run8.bind (run row17503Orientation.signs 8 0x40989052927692857285954397a19381a94182a0a2859183)) = box17503_15_gram806_run16 := by decide +kernel

private def box17503_15_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram806_run16.bind (run row17503Orientation.signs 4 0x4098905292769285))).map Grid.toRows)
private def box17503_15_gram806_run24 : Option (Grid 11) := box17503_15_gram806_run24Rows.map Grid.ofRows
private theorem box17503_15_gram806_run24_eq : (box17503_15_gram806_run16.bind (run row17503Orientation.signs 4 0x4098905292769285)) = box17503_15_gram806_run24 := by decide +kernel

private theorem box17503_15_gram806_run : box17503_15_gram804_right.bind (run row17503Orientation.signs 28 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a193814381a25153a851a8918484a140a1a381) = box17503_15_gram806_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a193814381a25153a851a8918484a140a1a381 box17503_15_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a19381 box17503_15_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40989052927692857285954397a19381a94182a0a2859183 box17503_15_gram806_run16_eq (box17503_15_gram806_run24_eq)))

def box17503_15_gram806 : Tree 11 := .close 28 0x40989052927692857285954397a19381a94182a0a2859183938182a0a285918382a075a154a193814381a25153a851a8918484a140a1a381
private theorem box17503_15_gram806_checked : box17503_15_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram804_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram806_run (by decide +kernel)

def box17503_15_gram804 : Tree 11 := .split 17 0x9183938191839381918350a8a0879381903151a870a89184918387a184a1a0818031 1 10 (96727131219248) box17503_15_gram805 box17503_15_gram806
private theorem box17503_15_gram804_checked : box17503_15_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram803_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram804_run box17503_15_gram804_left_eq box17503_15_gram804_right_eq box17503_15_gram805_checked box17503_15_gram806_checked

private def box17503_15_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram803_right.bind (run row17503Orientation.signs 6 0x918393819184918384a18031))).map Grid.toRows)
private def box17503_15_gram807_run0 : Option (Grid 11) := box17503_15_gram807_run0Rows.map Grid.ofRows
private theorem box17503_15_gram807_run0_eq : (box17503_15_gram803_right.bind (run row17503Orientation.signs 6 0x918393819184918384a18031)) = box17503_15_gram807_run0 := by decide +kernel

private theorem box17503_15_gram807_run : box17503_15_gram803_right.bind (run row17503Orientation.signs 6 0x918393819184918384a18031) = box17503_15_gram807_run0 :=
  box17503_15_gram807_run0_eq

private def box17503_15_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram807_run0 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram807_left : Option (Grid 11) := box17503_15_gram807_leftRows.map Grid.ofRows
private theorem box17503_15_gram807_left_eq : splitChild? row17503Orientation.signs box17503_15_gram807_run0 0 0 1 10 (96727131219248) false = box17503_15_gram807_left := by decide +kernel

private def box17503_15_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram807_run0 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram807_right : Option (Grid 11) := box17503_15_gram807_rightRows.map Grid.ofRows
private theorem box17503_15_gram807_right_eq : splitChild? row17503Orientation.signs box17503_15_gram807_run0 0 0 1 10 (96727131219248) true = box17503_15_gram807_right := by decide +kernel

private def box17503_15_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram807_left.bind (run row17503Orientation.signs 8 0x918393a897a1a9419183938143819184918387a184a1a3819381))).map Grid.toRows)
private def box17503_15_gram808_run0 : Option (Grid 11) := box17503_15_gram808_run0Rows.map Grid.ofRows
private theorem box17503_15_gram808_run0_eq : (box17503_15_gram807_left.bind (run row17503Orientation.signs 8 0x918393a897a1a9419183938143819184918387a184a1a3819381)) = box17503_15_gram808_run0 := by decide +kernel

private def box17503_15_gram808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram808_run0.bind (run row17503Orientation.signs 5 0x918393a897a1a9419183))).map Grid.toRows)
private def box17503_15_gram808_run8 : Option (Grid 11) := box17503_15_gram808_run8Rows.map Grid.ofRows
private theorem box17503_15_gram808_run8_eq : (box17503_15_gram808_run0.bind (run row17503Orientation.signs 5 0x918393a897a1a9419183)) = box17503_15_gram808_run8 := by decide +kernel

private theorem box17503_15_gram808_run : box17503_15_gram807_left.bind (run row17503Orientation.signs 13 0x918393a897a1a9419183938143819184918387a184a1a3819381) = box17503_15_gram808_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393a897a1a9419183938143819184918387a184a1a3819381 box17503_15_gram808_run0_eq (box17503_15_gram808_run8_eq)

private def box17503_15_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram808_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram808_left : Option (Grid 11) := box17503_15_gram808_leftRows.map Grid.ofRows
private theorem box17503_15_gram808_left_eq : splitChild? row17503Orientation.signs box17503_15_gram808_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram808_left := by decide +kernel

private def box17503_15_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram808_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram808_right : Option (Grid 11) := box17503_15_gram808_rightRows.map Grid.ofRows
private theorem box17503_15_gram808_right_eq : splitChild? row17503Orientation.signs box17503_15_gram808_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram808_right := by decide +kernel

private def box17503_15_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram808_left.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a1a2517251a941215097a875a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_15_gram809_run0 : Option (Grid 11) := box17503_15_gram809_run0Rows.map Grid.ofRows
private theorem box17503_15_gram809_run0_eq : (box17503_15_gram808_left.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a1a2517251a941215097a875a851a850a8918484a1a081a941)) = box17503_15_gram809_run0 := by decide +kernel

private def box17503_15_gram809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram809_run0.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a1a2517251a9412150))).map Grid.toRows)
private def box17503_15_gram809_run8 : Option (Grid 11) := box17503_15_gram809_run8Rows.map Grid.ofRows
private theorem box17503_15_gram809_run8_eq : (box17503_15_gram809_run0.bind (run row17503Orientation.signs 8 0x512021a9a2877296927692a1a2517251a9412150)) = box17503_15_gram809_run8 := by decide +kernel

private def box17503_15_gram809_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram809_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_15_gram809_run16 : Option (Grid 11) := box17503_15_gram809_run16Rows.map Grid.ofRows
private theorem box17503_15_gram809_run16_eq : (box17503_15_gram809_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_15_gram809_run16 := by decide +kernel

private theorem box17503_15_gram809_run : box17503_15_gram808_left.bind (run row17503Orientation.signs 18 0x512021a9a2877296927692a1a2517251a941215097a875a851a850a8918484a1a081a941) = box17503_15_gram809_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a9a2877296927692a1a2517251a941215097a875a851a850a8918484a1a081a941 box17503_15_gram809_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a9a2877296927692a1a2517251a9412150 box17503_15_gram809_run8_eq (box17503_15_gram809_run16_eq))

def box17503_15_gram809 : Tree 11 := .close 18 0x512021a9a2877296927692a1a2517251a941215097a875a851a850a8918484a1a081a941
private theorem box17503_15_gram809_checked : box17503_15_gram809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram808_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram809_run (by decide +kernel)

private def box17503_15_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram808_right.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a893a851a850a8918487a184a1a081a941))).map Grid.toRows)
private def box17503_15_gram810_run0 : Option (Grid 11) := box17503_15_gram810_run0Rows.map Grid.ofRows
private theorem box17503_15_gram810_run0_eq : (box17503_15_gram808_right.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a893a851a850a8918487a184a1a081a941)) = box17503_15_gram810_run0 := by decide +kernel

private def box17503_15_gram810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram810_run0.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_15_gram810_run8 : Option (Grid 11) := box17503_15_gram810_run8Rows.map Grid.ofRows
private theorem box17503_15_gram810_run8_eq : (box17503_15_gram810_run0.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a8)) = box17503_15_gram810_run8 := by decide +kernel

private def box17503_15_gram810_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram810_run8.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a287729692769543))).map Grid.toRows)
private def box17503_15_gram810_run16 : Option (Grid 11) := box17503_15_gram810_run16Rows.map Grid.ofRows
private theorem box17503_15_gram810_run16_eq : (box17503_15_gram810_run8.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a287729692769543)) = box17503_15_gram810_run16 := by decide +kernel

private def box17503_15_gram810_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram810_run16.bind (run row17503Orientation.signs 2 0x92519521))).map Grid.toRows)
private def box17503_15_gram810_run24 : Option (Grid 11) := box17503_15_gram810_run24Rows.map Grid.ofRows
private theorem box17503_15_gram810_run24_eq : (box17503_15_gram810_run16.bind (run row17503Orientation.signs 2 0x92519521)) = box17503_15_gram810_run24 := by decide +kernel

private theorem box17503_15_gram810_run : box17503_15_gram808_right.bind (run row17503Orientation.signs 26 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a893a851a850a8918487a184a1a081a941) = box17503_15_gram810_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a893a851a850a8918487a184a1a081a941 box17503_15_gram810_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a8 box17503_15_gram810_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9251952121305120321021a9a287729692769543 box17503_15_gram810_run16_eq (box17503_15_gram810_run24_eq)))

def box17503_15_gram810 : Tree 11 := .close 26 0x9251952121305120321021a9a28772969276954354a192a1a2517251a941215097a875a893a851a850a8918487a184a1a081a941
private theorem box17503_15_gram810_checked : box17503_15_gram810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram808_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram810_run (by decide +kernel)

def box17503_15_gram808 : Tree 11 := .split 13 0x918393a897a1a9419183938143819184918387a184a1a3819381 8 10 (-47612569446528) box17503_15_gram809 box17503_15_gram810
private theorem box17503_15_gram808_checked : box17503_15_gram808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram807_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram808_run box17503_15_gram808_left_eq box17503_15_gram808_right_eq box17503_15_gram809_checked box17503_15_gram810_checked

private def box17503_15_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram807_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a14381a94151a89184918384a1a3819381))).map Grid.toRows)
private def box17503_15_gram811_run0 : Option (Grid 11) := box17503_15_gram811_run0Rows.map Grid.ofRows
private theorem box17503_15_gram811_run0_eq : (box17503_15_gram807_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a14381a94151a89184918384a1a3819381)) = box17503_15_gram811_run0 := by decide +kernel

private def box17503_15_gram811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram811_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a1))).map Grid.toRows)
private def box17503_15_gram811_run8 : Option (Grid 11) := box17503_15_gram811_run8Rows.map Grid.ofRows
private theorem box17503_15_gram811_run8_eq : (box17503_15_gram811_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a1)) = box17503_15_gram811_run8 := by decide +kernel

private def box17503_15_gram811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram811_run8.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_15_gram811_run16 : Option (Grid 11) := box17503_15_gram811_run16Rows.map Grid.ofRows
private theorem box17503_15_gram811_run16_eq : (box17503_15_gram811_run8.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_15_gram811_run16 := by decide +kernel

private theorem box17503_15_gram811_run : box17503_15_gram807_right.bind (run row17503Orientation.signs 18 0x918393a8a941918393a8a941918393a897a175a14381a94151a89184918384a1a3819381) = box17503_15_gram811_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393a8a941918393a8a941918393a897a175a14381a94151a89184918384a1a3819381 box17503_15_gram811_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a8a941918393a897a175a1 box17503_15_gram811_run8_eq (box17503_15_gram811_run16_eq))

private def box17503_15_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram811_run16 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram811_left : Option (Grid 11) := box17503_15_gram811_leftRows.map Grid.ofRows
private theorem box17503_15_gram811_left_eq : splitChild? row17503Orientation.signs box17503_15_gram811_run16 0 0 8 10 (-47612569446528) false = box17503_15_gram811_left := by decide +kernel

private def box17503_15_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram811_run16 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram811_right : Option (Grid 11) := box17503_15_gram811_rightRows.map Grid.ofRows
private theorem box17503_15_gram811_right_eq : splitChild? row17503Orientation.signs box17503_15_gram811_run16 0 0 8 10 (-47612569446528) true = box17503_15_gram811_right := by decide +kernel

private def box17503_15_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram811_left.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941215097a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_15_gram812_run0 : Option (Grid 11) := box17503_15_gram812_run0Rows.map Grid.ofRows
private theorem box17503_15_gram812_run0_eq : (box17503_15_gram811_left.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941215097a851a850a8918484a1a081a941)) = box17503_15_gram812_run0 := by decide +kernel

private def box17503_15_gram812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram812_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941))).map Grid.toRows)
private def box17503_15_gram812_run8 : Option (Grid 11) := box17503_15_gram812_run8Rows.map Grid.ofRows
private theorem box17503_15_gram812_run8_eq : (box17503_15_gram812_run0.bind (run row17503Orientation.signs 8 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941)) = box17503_15_gram812_run8 := by decide +kernel

private def box17503_15_gram812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram812_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a25142519321213051203210))).map Grid.toRows)
private def box17503_15_gram812_run16 : Option (Grid 11) := box17503_15_gram812_run16Rows.map Grid.ofRows
private theorem box17503_15_gram812_run16_eq : (box17503_15_gram812_run8.bind (run row17503Orientation.signs 8 0x943242a1a291a25142519321213051203210)) = box17503_15_gram812_run16 := by decide +kernel

private def box17503_15_gram812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram812_run16.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_15_gram812_run24 : Option (Grid 11) := box17503_15_gram812_run24Rows.map Grid.ofRows
private theorem box17503_15_gram812_run24_eq : (box17503_15_gram812_run16.bind (run row17503Orientation.signs 1 0x9432)) = box17503_15_gram812_run24 := by decide +kernel

private theorem box17503_15_gram812_run : box17503_15_gram811_left.bind (run row17503Orientation.signs 25 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941215097a851a850a8918484a1a081a941) = box17503_15_gram812_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941215097a851a850a8918484a1a081a941 box17503_15_gram812_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941 box17503_15_gram812_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x943242a1a291a25142519321213051203210 box17503_15_gram812_run16_eq (box17503_15_gram812_run24_eq)))

def box17503_15_gram812 : Tree 11 := .close 25 0x943242a1a291a2514251932121305120321021a9927654a192a14381a2517251a941215097a851a850a8918484a1a081a941
private theorem box17503_15_gram812_checked : box17503_15_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram811_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram812_run (by decide +kernel)

private def box17503_15_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram811_right.bind (run row17503Orientation.signs 8 0x943242a1a291425193212130321021a9927654a1a2517251a941215097a851a850a8918487a184a1a081a941))).map Grid.toRows)
private def box17503_15_gram813_run0 : Option (Grid 11) := box17503_15_gram813_run0Rows.map Grid.ofRows
private theorem box17503_15_gram813_run0_eq : (box17503_15_gram811_right.bind (run row17503Orientation.signs 8 0x943242a1a291425193212130321021a9927654a1a2517251a941215097a851a850a8918487a184a1a081a941)) = box17503_15_gram813_run0 := by decide +kernel

private def box17503_15_gram813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram813_run0.bind (run row17503Orientation.signs 8 0x943242a1a291425193212130321021a9927654a1a2517251a9412150))).map Grid.toRows)
private def box17503_15_gram813_run8 : Option (Grid 11) := box17503_15_gram813_run8Rows.map Grid.ofRows
private theorem box17503_15_gram813_run8_eq : (box17503_15_gram813_run0.bind (run row17503Orientation.signs 8 0x943242a1a291425193212130321021a9927654a1a2517251a9412150)) = box17503_15_gram813_run8 := by decide +kernel

private def box17503_15_gram813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram813_run8.bind (run row17503Orientation.signs 6 0x943242a1a291425193212130))).map Grid.toRows)
private def box17503_15_gram813_run16 : Option (Grid 11) := box17503_15_gram813_run16Rows.map Grid.ofRows
private theorem box17503_15_gram813_run16_eq : (box17503_15_gram813_run8.bind (run row17503Orientation.signs 6 0x943242a1a291425193212130)) = box17503_15_gram813_run16 := by decide +kernel

private theorem box17503_15_gram813_run : box17503_15_gram811_right.bind (run row17503Orientation.signs 22 0x943242a1a291425193212130321021a9927654a1a2517251a941215097a851a850a8918487a184a1a081a941) = box17503_15_gram813_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x943242a1a291425193212130321021a9927654a1a2517251a941215097a851a850a8918487a184a1a081a941 box17503_15_gram813_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a291425193212130321021a9927654a1a2517251a9412150 box17503_15_gram813_run8_eq (box17503_15_gram813_run16_eq))

def box17503_15_gram813 : Tree 11 := .close 22 0x943242a1a291425193212130321021a9927654a1a2517251a941215097a851a850a8918487a184a1a081a941
private theorem box17503_15_gram813_checked : box17503_15_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram811_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram813_run (by decide +kernel)

def box17503_15_gram811 : Tree 11 := .split 18 0x918393a8a941918393a8a941918393a897a175a14381a94151a89184918384a1a3819381 8 10 (-47612569446528) box17503_15_gram812 box17503_15_gram813
private theorem box17503_15_gram811_checked : box17503_15_gram811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram807_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram811_run box17503_15_gram811_left_eq box17503_15_gram811_right_eq box17503_15_gram812_checked box17503_15_gram813_checked

def box17503_15_gram807 : Tree 11 := .split 6 0x918393819184918384a18031 1 10 (96727131219248) box17503_15_gram808 box17503_15_gram811
private theorem box17503_15_gram807_checked : box17503_15_gram807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram803_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram807_run box17503_15_gram807_left_eq box17503_15_gram807_right_eq box17503_15_gram808_checked box17503_15_gram811_checked

def box17503_15_gram803 : Tree 11 := .split 7 0xa087708387a187a575a195a851a8 1 8 (189161105121101) box17503_15_gram804 box17503_15_gram807
private theorem box17503_15_gram803_checked : box17503_15_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram802_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram803_run box17503_15_gram803_left_eq box17503_15_gram803_right_eq box17503_15_gram804_checked box17503_15_gram807_checked

private def box17503_15_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram802_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8))).map Grid.toRows)
private def box17503_15_gram814_run0 : Option (Grid 11) := box17503_15_gram814_run0Rows.map Grid.ofRows
private theorem box17503_15_gram814_run0_eq : (box17503_15_gram802_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8)) = box17503_15_gram814_run0 := by decide +kernel

private theorem box17503_15_gram814_run : box17503_15_gram802_right.bind (run row17503Orientation.signs 6 0xa087708387a187a575a151a8) = box17503_15_gram814_run0 :=
  box17503_15_gram814_run0_eq

private def box17503_15_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram814_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram814_left : Option (Grid 11) := box17503_15_gram814_leftRows.map Grid.ofRows
private theorem box17503_15_gram814_left_eq : splitChild? row17503Orientation.signs box17503_15_gram814_run0 0 0 1 8 (189161105121101) false = box17503_15_gram814_left := by decide +kernel

private def box17503_15_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram814_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram814_right : Option (Grid 11) := box17503_15_gram814_rightRows.map Grid.ofRows
private theorem box17503_15_gram814_right_eq : splitChild? row17503Orientation.signs box17503_15_gram814_run0 0 0 1 8 (189161105121101) true = box17503_15_gram814_right := by decide +kernel

private def box17503_15_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram814_left.bind (run row17503Orientation.signs 8 0x918393819183938171a851a8a0879184918387a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram815_run0 : Option (Grid 11) := box17503_15_gram815_run0Rows.map Grid.ofRows
private theorem box17503_15_gram815_run0_eq : (box17503_15_gram814_left.bind (run row17503Orientation.signs 8 0x918393819183938171a851a8a0879184918387a184a1a0818031)) = box17503_15_gram815_run0 := by decide +kernel

private def box17503_15_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram815_run0.bind (run row17503Orientation.signs 5 0x918393819183938171a8))).map Grid.toRows)
private def box17503_15_gram815_run8 : Option (Grid 11) := box17503_15_gram815_run8Rows.map Grid.ofRows
private theorem box17503_15_gram815_run8_eq : (box17503_15_gram815_run0.bind (run row17503Orientation.signs 5 0x918393819183938171a8)) = box17503_15_gram815_run8 := by decide +kernel

private theorem box17503_15_gram815_run : box17503_15_gram814_left.bind (run row17503Orientation.signs 13 0x918393819183938171a851a8a0879184918387a184a1a0818031) = box17503_15_gram815_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393819183938171a851a8a0879184918387a184a1a0818031 box17503_15_gram815_run0_eq (box17503_15_gram815_run8_eq)

private def box17503_15_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram815_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram815_left : Option (Grid 11) := box17503_15_gram815_leftRows.map Grid.ofRows
private theorem box17503_15_gram815_left_eq : splitChild? row17503Orientation.signs box17503_15_gram815_run8 0 0 1 10 (96727131219248) false = box17503_15_gram815_left := by decide +kernel

private def box17503_15_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram815_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram815_right : Option (Grid 11) := box17503_15_gram815_rightRows.map Grid.ofRows
private theorem box17503_15_gram815_right_eq : splitChild? row17503Orientation.signs box17503_15_gram815_run8 0 0 1 10 (96727131219248) true = box17503_15_gram815_right := by decide +kernel

private def box17503_15_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram815_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a851a850a8a087918487a184a1a081a251))).map Grid.toRows)
private def box17503_15_gram816_run0 : Option (Grid 11) := box17503_15_gram816_run0Rows.map Grid.ofRows
private theorem box17503_15_gram816_run0_eq : (box17503_15_gram815_left.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a851a850a8a087918487a184a1a081a251)) = box17503_15_gram816_run0 := by decide +kernel

private def box17503_15_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram816_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a8))).map Grid.toRows)
private def box17503_15_gram816_run8 : Option (Grid 11) := box17503_15_gram816_run8Rows.map Grid.ofRows
private theorem box17503_15_gram816_run8_eq : (box17503_15_gram816_run0.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a8)) = box17503_15_gram816_run8 := by decide +kernel

private def box17503_15_gram816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram816_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a1))).map Grid.toRows)
private def box17503_15_gram816_run16 : Option (Grid 11) := box17503_15_gram816_run16Rows.map Grid.ofRows
private theorem box17503_15_gram816_run16_eq : (box17503_15_gram816_run8.bind (run row17503Orientation.signs 8 0x943242a1a29132914381a251932142a02130321021a99276728575a1)) = box17503_15_gram816_run16 := by decide +kernel

private def box17503_15_gram816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram816_run16.bind (run row17503Orientation.signs 6 0x943242a1a29132914381a251))).map Grid.toRows)
private def box17503_15_gram816_run24 : Option (Grid 11) := box17503_15_gram816_run24Rows.map Grid.ofRows
private theorem box17503_15_gram816_run24_eq : (box17503_15_gram816_run16.bind (run row17503Orientation.signs 6 0x943242a1a29132914381a251)) = box17503_15_gram816_run24 := by decide +kernel

private theorem box17503_15_gram816_run : box17503_15_gram815_left.bind (run row17503Orientation.signs 30 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a851a850a8a087918487a184a1a081a251) = box17503_15_gram816_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a851a850a8a087918487a184a1a081a251 box17503_15_gram816_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a8 box17503_15_gram816_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a29132914381a251932142a02130321021a99276728575a1 box17503_15_gram816_run16_eq (box17503_15_gram816_run24_eq)))

def box17503_15_gram816 : Tree 11 := .close 30 0x943242a1a29132914381a251932142a02130321021a99276728575a140a197819381a251a94182a0215071a851a850a8a087918487a184a1a081a251
private theorem box17503_15_gram816_checked : box17503_15_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram815_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram816_run (by decide +kernel)

private def box17503_15_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram815_right.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a94153a851a8918484a154a140a1a381a371))).map Grid.toRows)
private def box17503_15_gram817_run0 : Option (Grid 11) := box17503_15_gram817_run0Rows.map Grid.ofRows
private theorem box17503_15_gram817_run0_eq : (box17503_15_gram815_right.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a94153a851a8918484a154a140a1a381a371)) = box17503_15_gram817_run0 := by decide +kernel

private def box17503_15_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram817_run0.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a941))).map Grid.toRows)
private def box17503_15_gram817_run8 : Option (Grid 11) := box17503_15_gram817_run8Rows.map Grid.ofRows
private theorem box17503_15_gram817_run8_eq : (box17503_15_gram817_run0.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a941)) = box17503_15_gram817_run8 := by decide +kernel

private def box17503_15_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram817_run8.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240))).map Grid.toRows)
private def box17503_15_gram817_run16 : Option (Grid 11) := box17503_15_gram817_run16Rows.map Grid.ofRows
private theorem box17503_15_gram817_run16_eq : (box17503_15_gram817_run8.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240)) = box17503_15_gram817_run16 := by decide +kernel

private def box17503_15_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram817_run16.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941))).map Grid.toRows)
private def box17503_15_gram817_run24 : Option (Grid 11) := box17503_15_gram817_run24Rows.map Grid.ofRows
private theorem box17503_15_gram817_run24_eq : (box17503_15_gram817_run16.bind (run row17503Orientation.signs 8 0x312021a44293a2513240213093a842989276978172514251a941)) = box17503_15_gram817_run24 := by decide +kernel

private def box17503_15_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram817_run24.bind (run row17503Orientation.signs 5 0x312021a44293a2513240))).map Grid.toRows)
private def box17503_15_gram817_run32 : Option (Grid 11) := box17503_15_gram817_run32Rows.map Grid.ofRows
private theorem box17503_15_gram817_run32_eq : (box17503_15_gram817_run24.bind (run row17503Orientation.signs 5 0x312021a44293a2513240)) = box17503_15_gram817_run32 := by decide +kernel

private theorem box17503_15_gram817_run : box17503_15_gram815_right.bind (run row17503Orientation.signs 37 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a94153a851a8918484a154a140a1a381a371) = box17503_15_gram817_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a94153a851a8918484a154a140a1a381a371 box17503_15_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a941 box17503_15_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240 box17503_15_gram817_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a44293a2513240213093a842989276978172514251a941 box17503_15_gram817_run24_eq (box17503_15_gram817_run32_eq))))

def box17503_15_gram817 : Tree 11 := .close 37 0x312021a44293a2513240213093a842989276978172514251a941923182a0324021309183a25142513240213093a8325475a154a143814251a94153a851a8918484a154a140a1a381a371
private theorem box17503_15_gram817_checked : box17503_15_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram815_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram817_run (by decide +kernel)

def box17503_15_gram815 : Tree 11 := .split 13 0x918393819183938171a851a8a0879184918387a184a1a0818031 1 10 (96727131219248) box17503_15_gram816 box17503_15_gram817
private theorem box17503_15_gram815_checked : box17503_15_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram814_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram815_run box17503_15_gram815_left_eq box17503_15_gram815_right_eq box17503_15_gram816_checked box17503_15_gram817_checked

private def box17503_15_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram814_right.bind (run row17503Orientation.signs 8 0x93819183938170a89184918384a1a0818031))).map Grid.toRows)
private def box17503_15_gram818_run0 : Option (Grid 11) := box17503_15_gram818_run0Rows.map Grid.ofRows
private theorem box17503_15_gram818_run0_eq : (box17503_15_gram814_right.bind (run row17503Orientation.signs 8 0x93819183938170a89184918384a1a0818031)) = box17503_15_gram818_run0 := by decide +kernel

private def box17503_15_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram818_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_15_gram818_run8 : Option (Grid 11) := box17503_15_gram818_run8Rows.map Grid.ofRows
private theorem box17503_15_gram818_run8_eq : (box17503_15_gram818_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram818_run8 := by decide +kernel

private theorem box17503_15_gram818_run : box17503_15_gram814_right.bind (run row17503Orientation.signs 9 0x93819183938170a89184918384a1a0818031) = box17503_15_gram818_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93819183938170a89184918384a1a0818031 box17503_15_gram818_run0_eq (box17503_15_gram818_run8_eq)

private def box17503_15_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram818_run8 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram818_left : Option (Grid 11) := box17503_15_gram818_leftRows.map Grid.ofRows
private theorem box17503_15_gram818_left_eq : splitChild? row17503Orientation.signs box17503_15_gram818_run8 0 0 1 10 (96727131219248) false = box17503_15_gram818_left := by decide +kernel

private def box17503_15_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram818_run8 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram818_right : Option (Grid 11) := box17503_15_gram818_rightRows.map Grid.ofRows
private theorem box17503_15_gram818_right_eq : splitChild? row17503Orientation.signs box17503_15_gram818_run8 0 0 1 10 (96727131219248) true = box17503_15_gram818_right := by decide +kernel

private def box17503_15_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram818_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9414381a37171a8a0879184918387a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram819_run0 : Option (Grid 11) := box17503_15_gram819_run0Rows.map Grid.ofRows
private theorem box17503_15_gram819_run0_eq : (box17503_15_gram818_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9414381a37171a8a0879184918387a184a1a381a081)) = box17503_15_gram819_run0 := by decide +kernel

private def box17503_15_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram819_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9414381a371))).map Grid.toRows)
private def box17503_15_gram819_run8 : Option (Grid 11) := box17503_15_gram819_run8Rows.map Grid.ofRows
private theorem box17503_15_gram819_run8_eq : (box17503_15_gram819_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a9414381a371)) = box17503_15_gram819_run8 := by decide +kernel

private theorem box17503_15_gram819_run : box17503_15_gram818_left.bind (run row17503Orientation.signs 16 0x918393a8a941918393a8a9414381a37171a8a0879184918387a184a1a381a081) = box17503_15_gram819_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a941918393a8a9414381a37171a8a0879184918387a184a1a381a081 box17503_15_gram819_run0_eq (box17503_15_gram819_run8_eq)

private def box17503_15_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram819_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram819_left : Option (Grid 11) := box17503_15_gram819_leftRows.map Grid.ofRows
private theorem box17503_15_gram819_left_eq : splitChild? row17503Orientation.signs box17503_15_gram819_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram819_left := by decide +kernel

private def box17503_15_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram819_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram819_right : Option (Grid 11) := box17503_15_gram819_rightRows.map Grid.ofRows
private theorem box17503_15_gram819_right_eq : splitChild? row17503Orientation.signs box17503_15_gram819_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram819_right := by decide +kernel

private def box17503_15_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram819_left.bind (run row17503Orientation.signs 8 0x725121305120321021a9a2877296927675a192a1a2517251a941215097a875a851a850a8918484a1a941))).map Grid.toRows)
private def box17503_15_gram820_run0 : Option (Grid 11) := box17503_15_gram820_run0Rows.map Grid.ofRows
private theorem box17503_15_gram820_run0_eq : (box17503_15_gram819_left.bind (run row17503Orientation.signs 8 0x725121305120321021a9a2877296927675a192a1a2517251a941215097a875a851a850a8918484a1a941)) = box17503_15_gram820_run0 := by decide +kernel

private def box17503_15_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram820_run0.bind (run row17503Orientation.signs 8 0x725121305120321021a9a2877296927675a192a1a2517251a941))).map Grid.toRows)
private def box17503_15_gram820_run8 : Option (Grid 11) := box17503_15_gram820_run8Rows.map Grid.ofRows
private theorem box17503_15_gram820_run8_eq : (box17503_15_gram820_run0.bind (run row17503Orientation.signs 8 0x725121305120321021a9a2877296927675a192a1a2517251a941)) = box17503_15_gram820_run8 := by decide +kernel

private def box17503_15_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram820_run8.bind (run row17503Orientation.signs 5 0x725121305120321021a9))).map Grid.toRows)
private def box17503_15_gram820_run16 : Option (Grid 11) := box17503_15_gram820_run16Rows.map Grid.ofRows
private theorem box17503_15_gram820_run16_eq : (box17503_15_gram820_run8.bind (run row17503Orientation.signs 5 0x725121305120321021a9)) = box17503_15_gram820_run16 := by decide +kernel

private theorem box17503_15_gram820_run : box17503_15_gram819_left.bind (run row17503Orientation.signs 21 0x725121305120321021a9a2877296927675a192a1a2517251a941215097a875a851a850a8918484a1a941) = box17503_15_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x725121305120321021a9a2877296927675a192a1a2517251a941215097a875a851a850a8918484a1a941 box17503_15_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x725121305120321021a9a2877296927675a192a1a2517251a941 box17503_15_gram820_run8_eq (box17503_15_gram820_run16_eq))

def box17503_15_gram820 : Tree 11 := .close 21 0x725121305120321021a9a2877296927675a192a1a2517251a941215097a875a851a850a8918484a1a941
private theorem box17503_15_gram820_checked : box17503_15_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram820_run (by decide +kernel)

private def box17503_15_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram819_right.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941))).map Grid.toRows)
private def box17503_15_gram821_run0 : Option (Grid 11) := box17503_15_gram821_run0Rows.map Grid.ofRows
private theorem box17503_15_gram821_run0_eq : (box17503_15_gram819_right.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941)) = box17503_15_gram821_run0 := by decide +kernel

private def box17503_15_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram821_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_15_gram821_run8 : Option (Grid 11) := box17503_15_gram821_run8Rows.map Grid.ofRows
private theorem box17503_15_gram821_run8_eq : (box17503_15_gram821_run0.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a8)) = box17503_15_gram821_run8 := by decide +kernel

private def box17503_15_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram821_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a28772969276))).map Grid.toRows)
private def box17503_15_gram821_run16 : Option (Grid 11) := box17503_15_gram821_run16Rows.map Grid.ofRows
private theorem box17503_15_gram821_run16_eq : (box17503_15_gram821_run8.bind (run row17503Orientation.signs 8 0x934242a1a2913291a251425193212130321021a9a28772969276)) = box17503_15_gram821_run16 := by decide +kernel

private def box17503_15_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram821_run16.bind (run row17503Orientation.signs 5 0x934242a1a2913291a251))).map Grid.toRows)
private def box17503_15_gram821_run24 : Option (Grid 11) := box17503_15_gram821_run24Rows.map Grid.ofRows
private theorem box17503_15_gram821_run24_eq : (box17503_15_gram821_run16.bind (run row17503Orientation.signs 5 0x934242a1a2913291a251)) = box17503_15_gram821_run24 := by decide +kernel

private theorem box17503_15_gram821_run : box17503_15_gram819_right.bind (run row17503Orientation.signs 29 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941) = box17503_15_gram821_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941 box17503_15_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a8 box17503_15_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x934242a1a2913291a251425193212130321021a9a28772969276 box17503_15_gram821_run16_eq (box17503_15_gram821_run24_eq)))

def box17503_15_gram821 : Tree 11 := .close 29 0x934242a1a2913291a251425193212130321021a9a2877296927654a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941
private theorem box17503_15_gram821_checked : box17503_15_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram821_run (by decide +kernel)

def box17503_15_gram819 : Tree 11 := .split 16 0x918393a8a941918393a8a9414381a37171a8a0879184918387a184a1a381a081 8 10 (-35333929003348) box17503_15_gram820 box17503_15_gram821
private theorem box17503_15_gram819_checked : box17503_15_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram818_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram819_run box17503_15_gram819_left_eq box17503_15_gram819_right_eq box17503_15_gram820_checked box17503_15_gram821_checked

private def box17503_15_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram818_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941903193a851a89184918384a1a381a941))).map Grid.toRows)
private def box17503_15_gram822_run0 : Option (Grid 11) := box17503_15_gram822_run0Rows.map Grid.ofRows
private theorem box17503_15_gram822_run0_eq : (box17503_15_gram818_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941903193a851a89184918384a1a381a941)) = box17503_15_gram822_run0 := by decide +kernel

private def box17503_15_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941))).map Grid.toRows)
private def box17503_15_gram822_run8 : Option (Grid 11) := box17503_15_gram822_run8Rows.map Grid.ofRows
private theorem box17503_15_gram822_run8_eq : (box17503_15_gram822_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941)) = box17503_15_gram822_run8 := by decide +kernel

private def box17503_15_gram822_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a941))).map Grid.toRows)
private def box17503_15_gram822_run16 : Option (Grid 11) := box17503_15_gram822_run16Rows.map Grid.ofRows
private theorem box17503_15_gram822_run16_eq : (box17503_15_gram822_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a941)) = box17503_15_gram822_run16 := by decide +kernel

private def box17503_15_gram822_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_run16.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_15_gram822_run24 : Option (Grid 11) := box17503_15_gram822_run24Rows.map Grid.ofRows
private theorem box17503_15_gram822_run24_eq : (box17503_15_gram822_run16.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8)) = box17503_15_gram822_run24 := by decide +kernel

private def box17503_15_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_run24.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183))).map Grid.toRows)
private def box17503_15_gram822_run32 : Option (Grid 11) := box17503_15_gram822_run32Rows.map Grid.ofRows
private theorem box17503_15_gram822_run32_eq : (box17503_15_gram822_run24.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183)) = box17503_15_gram822_run32 := by decide +kernel

private def box17503_15_gram822_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_run32.bind (run row17503Orientation.signs 3 0x93a89183a941))).map Grid.toRows)
private def box17503_15_gram822_run40 : Option (Grid 11) := box17503_15_gram822_run40Rows.map Grid.ofRows
private theorem box17503_15_gram822_run40_eq : (box17503_15_gram822_run32.bind (run row17503Orientation.signs 3 0x93a89183a941)) = box17503_15_gram822_run40 := by decide +kernel

private theorem box17503_15_gram822_run : box17503_15_gram818_right.bind (run row17503Orientation.signs 43 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941903193a851a89184918384a1a381a941) = box17503_15_gram822_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941903193a851a89184918384a1a381a941 box17503_15_gram822_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941 box17503_15_gram822_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a941 box17503_15_gram822_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8 box17503_15_gram822_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93a89183a94193a89183a94193a89183a94193a89183 box17503_15_gram822_run32_eq (box17503_15_gram822_run40_eq)))))

private def box17503_15_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram822_run40 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram822_left : Option (Grid 11) := box17503_15_gram822_leftRows.map Grid.ofRows
private theorem box17503_15_gram822_left_eq : splitChild? row17503Orientation.signs box17503_15_gram822_run40 0 0 8 10 (-35333929003348) false = box17503_15_gram822_left := by decide +kernel

private def box17503_15_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram822_run40 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram822_right : Option (Grid 11) := box17503_15_gram822_rightRows.map Grid.ofRows
private theorem box17503_15_gram822_right_eq : splitChild? row17503Orientation.signs box17503_15_gram822_run40 0 0 8 10 (-35333929003348) true = box17503_15_gram822_right := by decide +kernel

private def box17503_15_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_left.bind (run row17503Orientation.signs 8 0x843043104098905292a19276954354a14381a2517251215097a895a875a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram823_run0 : Option (Grid 11) := box17503_15_gram823_run0Rows.map Grid.ofRows
private theorem box17503_15_gram823_run0_eq : (box17503_15_gram822_left.bind (run row17503Orientation.signs 8 0x843043104098905292a19276954354a14381a2517251215097a895a875a853a851a850a884a140a1a381a081)) = box17503_15_gram823_run0 := by decide +kernel

private def box17503_15_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram823_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a19276954354a14381a2517251215097a895a8))).map Grid.toRows)
private def box17503_15_gram823_run8 : Option (Grid 11) := box17503_15_gram823_run8Rows.map Grid.ofRows
private theorem box17503_15_gram823_run8_eq : (box17503_15_gram823_run0.bind (run row17503Orientation.signs 8 0x843043104098905292a19276954354a14381a2517251215097a895a8)) = box17503_15_gram823_run8 := by decide +kernel

private def box17503_15_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram823_run8.bind (run row17503Orientation.signs 6 0x843043104098905292a19276))).map Grid.toRows)
private def box17503_15_gram823_run16 : Option (Grid 11) := box17503_15_gram823_run16Rows.map Grid.ofRows
private theorem box17503_15_gram823_run16_eq : (box17503_15_gram823_run8.bind (run row17503Orientation.signs 6 0x843043104098905292a19276)) = box17503_15_gram823_run16 := by decide +kernel

private theorem box17503_15_gram823_run : box17503_15_gram822_left.bind (run row17503Orientation.signs 22 0x843043104098905292a19276954354a14381a2517251215097a895a875a853a851a850a884a140a1a381a081) = box17503_15_gram823_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x843043104098905292a19276954354a14381a2517251215097a895a875a853a851a850a884a140a1a381a081 box17503_15_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x843043104098905292a19276954354a14381a2517251215097a895a8 box17503_15_gram823_run8_eq (box17503_15_gram823_run16_eq))

def box17503_15_gram823 : Tree 11 := .close 22 0x843043104098905292a19276954354a14381a2517251215097a895a875a853a851a850a884a140a1a381a081
private theorem box17503_15_gram823_checked : box17503_15_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram822_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram823_run (by decide +kernel)

private def box17503_15_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram822_right.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398a0879184918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram824_run0 : Option (Grid 11) := box17503_15_gram824_run0Rows.map Grid.ofRows
private theorem box17503_15_gram824_run0_eq : (box17503_15_gram822_right.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398a0879184918387a184a1a381a081a941)) = box17503_15_gram824_run0 := by decide +kernel

private def box17503_15_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram824_run0.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398))).map Grid.toRows)
private def box17503_15_gram824_run8 : Option (Grid 11) := box17503_15_gram824_run8Rows.map Grid.ofRows
private theorem box17503_15_gram824_run8_eq : (box17503_15_gram824_run0.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398)) = box17503_15_gram824_run8 := by decide +kernel

private def box17503_15_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram824_run8.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941))).map Grid.toRows)
private def box17503_15_gram824_run16 : Option (Grid 11) := box17503_15_gram824_run16Rows.map Grid.ofRows
private theorem box17503_15_gram824_run16_eq : (box17503_15_gram824_run8.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941)) = box17503_15_gram824_run16 := by decide +kernel

private def box17503_15_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram824_run16.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296))).map Grid.toRows)
private def box17503_15_gram824_run24 : Option (Grid 11) := box17503_15_gram824_run24Rows.map Grid.ofRows
private theorem box17503_15_gram824_run24_eq : (box17503_15_gram824_run16.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296)) = box17503_15_gram824_run24 := by decide +kernel

private def box17503_15_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram824_run24.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1))).map Grid.toRows)
private def box17503_15_gram824_run32 : Option (Grid 11) := box17503_15_gram824_run32Rows.map Grid.ofRows
private theorem box17503_15_gram824_run32_eq : (box17503_15_gram824_run24.bind (run row17503Orientation.signs 8 0x84104098906292a1a271a251a94121307296927691839243607240a1)) = box17503_15_gram824_run32 := by decide +kernel

private def box17503_15_gram824_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram824_run32.bind (run row17503Orientation.signs 6 0x84104098906292a1a271a251))).map Grid.toRows)
private def box17503_15_gram824_run40 : Option (Grid 11) := box17503_15_gram824_run40Rows.map Grid.ofRows
private theorem box17503_15_gram824_run40_eq : (box17503_15_gram824_run32.bind (run row17503Orientation.signs 6 0x84104098906292a1a271a251)) = box17503_15_gram824_run40 := by decide +kernel

private theorem box17503_15_gram824_run : box17503_15_gram822_right.bind (run row17503Orientation.signs 46 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398a0879184918387a184a1a381a081a941) = box17503_15_gram824_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398a0879184918387a184a1a381a081a941 box17503_15_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398 box17503_15_gram824_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941 box17503_15_gram824_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296 box17503_15_gram824_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x84104098906292a1a271a251a94121307296927691839243607240a1 box17503_15_gram824_run32_eq (box17503_15_gram824_run40_eq)))))

def box17503_15_gram824 : Tree 11 := .close 46 0x84104098906292a1a271a251a94121307296927691839243607240a1725142513240213097a893a8a0877296325475a154a192a140a1a2514251a941215097a853a871a851a870a850a84398a0879184918387a184a1a381a081a941
private theorem box17503_15_gram824_checked : box17503_15_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram822_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram824_run (by decide +kernel)

def box17503_15_gram822 : Tree 11 := .split 43 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8918354a14381a941903193a851a89184918384a1a381a941 8 10 (-35333929003348) box17503_15_gram823 box17503_15_gram824
private theorem box17503_15_gram822_checked : box17503_15_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram818_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram822_run box17503_15_gram822_left_eq box17503_15_gram822_right_eq box17503_15_gram823_checked box17503_15_gram824_checked

def box17503_15_gram818 : Tree 11 := .split 9 0x93819183938170a89184918384a1a0818031 1 10 (96727131219248) box17503_15_gram819 box17503_15_gram822
private theorem box17503_15_gram818_checked : box17503_15_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram818_run box17503_15_gram818_left_eq box17503_15_gram818_right_eq box17503_15_gram819_checked box17503_15_gram822_checked

def box17503_15_gram814 : Tree 11 := .split 6 0xa087708387a187a575a151a8 1 8 (189161105121101) box17503_15_gram815 box17503_15_gram818
private theorem box17503_15_gram814_checked : box17503_15_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram802_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram814_run box17503_15_gram814_left_eq box17503_15_gram814_right_eq box17503_15_gram815_checked box17503_15_gram818_checked

def box17503_15_gram802 : Tree 11 := .split 1 0x51a4 8 10 (-41473249224938) box17503_15_gram803 box17503_15_gram814
theorem box17503_15_gram802_checked : box17503_15_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram788_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram802_run box17503_15_gram802_left_eq box17503_15_gram802_right_eq box17503_15_gram803_checked box17503_15_gram814_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
