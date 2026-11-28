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
private theorem box17503_15_gram2089_run : box17503_15_gram2057_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2057_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2057_right

private def box17503_15_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_right 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2089_left : Option (Grid 11) := box17503_15_gram2089_leftRows.map Grid.ofRows
private theorem box17503_15_gram2089_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_right 0 0 8 10 (-41473249224938) false = box17503_15_gram2089_left := by decide +kernel

private def box17503_15_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_right 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2089_right : Option (Grid 11) := box17503_15_gram2089_rightRows.map Grid.ofRows
private theorem box17503_15_gram2089_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_right 0 0 8 10 (-41473249224938) true = box17503_15_gram2089_right := by decide +kernel

private theorem box17503_15_gram2090_run : box17503_15_gram2089_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2089_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2089_left

private def box17503_15_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2089_left 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2090_left : Option (Grid 11) := box17503_15_gram2090_leftRows.map Grid.ofRows
private theorem box17503_15_gram2090_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2089_left 0 0 1 8 (189161105121101) false = box17503_15_gram2090_left := by decide +kernel

private def box17503_15_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2089_left 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2090_right : Option (Grid 11) := box17503_15_gram2090_rightRows.map Grid.ofRows
private theorem box17503_15_gram2090_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2089_left 0 0 1 8 (189161105121101) true = box17503_15_gram2090_right := by decide +kernel

private def box17503_15_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2090_left.bind (run row17503Orientation.signs 8 0x938190a4918487a3918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram2091_run0 : Option (Grid 11) := box17503_15_gram2091_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2091_run0_eq : (box17503_15_gram2090_left.bind (run row17503Orientation.signs 8 0x938190a4918487a3918384a140a1a3819381a0818031)) = box17503_15_gram2091_run0 := by decide +kernel

private def box17503_15_gram2091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2091_run0.bind (run row17503Orientation.signs 3 0x938190a49184))).map Grid.toRows)
private def box17503_15_gram2091_run8 : Option (Grid 11) := box17503_15_gram2091_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2091_run8_eq : (box17503_15_gram2091_run0.bind (run row17503Orientation.signs 3 0x938190a49184)) = box17503_15_gram2091_run8 := by decide +kernel

private theorem box17503_15_gram2091_run : box17503_15_gram2090_left.bind (run row17503Orientation.signs 11 0x938190a4918487a3918384a140a1a3819381a0818031) = box17503_15_gram2091_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x938190a4918487a3918384a140a1a3819381a0818031 box17503_15_gram2091_run0_eq (box17503_15_gram2091_run8_eq)

private def box17503_15_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2091_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2091_left : Option (Grid 11) := box17503_15_gram2091_leftRows.map Grid.ofRows
private theorem box17503_15_gram2091_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2091_run8 0 0 1 10 (121284412105608) false = box17503_15_gram2091_left := by decide +kernel

private def box17503_15_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2091_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2091_right : Option (Grid 11) := box17503_15_gram2091_rightRows.map Grid.ofRows
private theorem box17503_15_gram2091_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2091_run8 0 0 1 10 (121284412105608) true = box17503_15_gram2091_right := by decide +kernel

private def box17503_15_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2091_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a075a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram2092_run0 : Option (Grid 11) := box17503_15_gram2092_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2092_run0_eq : (box17503_15_gram2091_left.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a075a1a25151a8918484a1a081)) = box17503_15_gram2092_run0 := by decide +kernel

private def box17503_15_gram2092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_15_gram2092_run8 : Option (Grid 11) := box17503_15_gram2092_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2092_run8_eq : (box17503_15_gram2092_run0.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0)) = box17503_15_gram2092_run8 := by decide +kernel

private def box17503_15_gram2092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a2859183))).map Grid.toRows)
private def box17503_15_gram2092_run16 : Option (Grid 11) := box17503_15_gram2092_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2092_run16_eq : (box17503_15_gram2092_run8.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a2859183)) = box17503_15_gram2092_run16 := by decide +kernel

private def box17503_15_gram2092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285))).map Grid.toRows)
private def box17503_15_gram2092_run24 : Option (Grid 11) := box17503_15_gram2092_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2092_run24_eq : (box17503_15_gram2092_run16.bind (run row17503Orientation.signs 8 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285)) = box17503_15_gram2092_run24 := by decide +kernel

private def box17503_15_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_run24.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0))).map Grid.toRows)
private def box17503_15_gram2092_run32 : Option (Grid 11) := box17503_15_gram2092_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2092_run32_eq : (box17503_15_gram2092_run24.bind (run row17503Orientation.signs 4 0x93a8a285a94182a0)) = box17503_15_gram2092_run32 := by decide +kernel

private theorem box17503_15_gram2092_run : box17503_15_gram2091_left.bind (run row17503Orientation.signs 36 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a075a1a25151a8918484a1a081) = box17503_15_gram2092_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a075a1a25151a8918484a1a081 box17503_15_gram2092_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0 box17503_15_gram2092_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a2859183 box17503_15_gram2092_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285 box17503_15_gram2092_run24_eq (box17503_15_gram2092_run32_eq))))

private def box17503_15_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2092_run32 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2092_left : Option (Grid 11) := box17503_15_gram2092_leftRows.map Grid.ofRows
private theorem box17503_15_gram2092_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2092_run32 0 0 8 10 (-47612569446528) false = box17503_15_gram2092_left := by decide +kernel

private def box17503_15_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2092_run32 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2092_right : Option (Grid 11) := box17503_15_gram2092_rightRows.map Grid.ofRows
private theorem box17503_15_gram2092_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2092_run32 0 0 8 10 (-47612569446528) true = box17503_15_gram2092_right := by decide +kernel

private def box17503_15_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_left.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a095a853a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2093_run0 : Option (Grid 11) := box17503_15_gram2093_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2093_run0_eq : (box17503_15_gram2092_left.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a095a853a851a850a8a285918484a140a1a381a08182a0)) = box17503_15_gram2093_run0 := by decide +kernel

private def box17503_15_gram2093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2093_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a095a853a851a8))).map Grid.toRows)
private def box17503_15_gram2093_run8 : Option (Grid 11) := box17503_15_gram2093_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2093_run8_eq : (box17503_15_gram2093_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a095a853a851a8)) = box17503_15_gram2093_run8 := by decide +kernel

private def box17503_15_gram2093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2093_run8.bind (run row17503Orientation.signs 7 0x8094905292769285954397a154a1))).map Grid.toRows)
private def box17503_15_gram2093_run16 : Option (Grid 11) := box17503_15_gram2093_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2093_run16_eq : (box17503_15_gram2093_run8.bind (run row17503Orientation.signs 7 0x8094905292769285954397a154a1)) = box17503_15_gram2093_run16 := by decide +kernel

private theorem box17503_15_gram2093_run : box17503_15_gram2092_left.bind (run row17503Orientation.signs 23 0x8094905292769285954397a154a143817251a94182a021a095a853a851a850a8a285918484a140a1a381a08182a0) = box17503_15_gram2093_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292769285954397a154a143817251a94182a021a095a853a851a850a8a285918484a140a1a381a08182a0 box17503_15_gram2093_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292769285954397a154a143817251a94182a021a095a853a851a8 box17503_15_gram2093_run8_eq (box17503_15_gram2093_run16_eq))

def box17503_15_gram2093 : Tree 11 := .close 23 0x8094905292769285954397a154a143817251a94182a021a095a853a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_15_gram2093_checked : box17503_15_gram2093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2092_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2093_run (by decide +kernel)

private def box17503_15_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2092_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8a2859184918387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_15_gram2094_run0 : Option (Grid 11) := box17503_15_gram2094_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2094_run0_eq : (box17503_15_gram2092_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8a2859184918387a184a1a381a08182a0)) = box17503_15_gram2094_run0 := by decide +kernel

private def box17503_15_gram2094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2094_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8))).map Grid.toRows)
private def box17503_15_gram2094_run8 : Option (Grid 11) := box17503_15_gram2094_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2094_run8_eq : (box17503_15_gram2094_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8)) = box17503_15_gram2094_run8 := by decide +kernel

private def box17503_15_gram2094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2094_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381))).map Grid.toRows)
private def box17503_15_gram2094_run16 : Option (Grid 11) := box17503_15_gram2094_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2094_run16_eq : (box17503_15_gram2094_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381)) = box17503_15_gram2094_run16 := by decide +kernel

private def box17503_15_gram2094_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2094_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a87296))).map Grid.toRows)
private def box17503_15_gram2094_run24 : Option (Grid 11) := box17503_15_gram2094_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2094_run24_eq : (box17503_15_gram2094_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859762725182a021a097a895a87296)) = box17503_15_gram2094_run24 := by decide +kernel

private def box17503_15_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2094_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_15_gram2094_run32 : Option (Grid 11) := box17503_15_gram2094_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2094_run32_eq : (box17503_15_gram2094_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_15_gram2094_run32 := by decide +kernel

private theorem box17503_15_gram2094_run : box17503_15_gram2092_right.bind (run row17503Orientation.signs 37 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8a2859184918387a184a1a381a08182a0) = box17503_15_gram2094_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8a2859184918387a184a1a381a08182a0 box17503_15_gram2094_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8 box17503_15_gram2094_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381 box17503_15_gram2094_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28592859762725182a021a097a895a87296 box17503_15_gram2094_run24_eq (box17503_15_gram2094_run32_eq))))

def box17503_15_gram2094 : Tree 11 := .close 37 0x21a7219772969276a28592859762725182a021a097a895a872969276a2859285954397a175a154a14381a2517251a94182a021a093a853a851a8a2859184918387a184a1a381a08182a0
private theorem box17503_15_gram2094_checked : box17503_15_gram2094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2092_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2094_run (by decide +kernel)

def box17503_15_gram2092 : Tree 11 := .split 36 0x93a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a075a1a25151a8918484a1a081 8 10 (-47612569446528) box17503_15_gram2093 box17503_15_gram2094
private theorem box17503_15_gram2092_checked : box17503_15_gram2092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2091_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2092_run box17503_15_gram2092_left_eq box17503_15_gram2092_right_eq box17503_15_gram2093_checked box17503_15_gram2094_checked

private def box17503_15_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2091_right.bind (run row17503Orientation.signs 8 0x954393a8a94393a854a14381a94153a851a8918384a1a381))).map Grid.toRows)
private def box17503_15_gram2095_run0 : Option (Grid 11) := box17503_15_gram2095_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2095_run0_eq : (box17503_15_gram2091_right.bind (run row17503Orientation.signs 8 0x954393a8a94393a854a14381a94153a851a8918384a1a381)) = box17503_15_gram2095_run0 := by decide +kernel

private def box17503_15_gram2095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2095_run0.bind (run row17503Orientation.signs 4 0x954393a8a94393a8))).map Grid.toRows)
private def box17503_15_gram2095_run8 : Option (Grid 11) := box17503_15_gram2095_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2095_run8_eq : (box17503_15_gram2095_run0.bind (run row17503Orientation.signs 4 0x954393a8a94393a8)) = box17503_15_gram2095_run8 := by decide +kernel

private theorem box17503_15_gram2095_run : box17503_15_gram2091_right.bind (run row17503Orientation.signs 12 0x954393a8a94393a854a14381a94153a851a8918384a1a381) = box17503_15_gram2095_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954393a8a94393a854a14381a94153a851a8918384a1a381 box17503_15_gram2095_run0_eq (box17503_15_gram2095_run8_eq)

private def box17503_15_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2095_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2095_left : Option (Grid 11) := box17503_15_gram2095_leftRows.map Grid.ofRows
private theorem box17503_15_gram2095_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2095_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2095_left := by decide +kernel

private def box17503_15_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2095_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2095_right : Option (Grid 11) := box17503_15_gram2095_rightRows.map Grid.ofRows
private theorem box17503_15_gram2095_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2095_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2095_right := by decide +kernel

private def box17503_15_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2095_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a850a8918487a3a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2096_run0 : Option (Grid 11) := box17503_15_gram2096_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2096_run0_eq : (box17503_15_gram2095_left.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a850a8918487a3a94384a140a1a381a081)) = box17503_15_gram2096_run0 := by decide +kernel

private def box17503_15_gram2096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2096_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a8))).map Grid.toRows)
private def box17503_15_gram2096_run8 : Option (Grid 11) := box17503_15_gram2096_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2096_run8_eq : (box17503_15_gram2096_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a8)) = box17503_15_gram2096_run8 := by decide +kernel

private def box17503_15_gram2096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2096_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8))).map Grid.toRows)
private def box17503_15_gram2096_run16 : Option (Grid 11) := box17503_15_gram2096_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2096_run16_eq : (box17503_15_gram2096_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8)) = box17503_15_gram2096_run16 := by decide +kernel

private def box17503_15_gram2096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2096_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989276))).map Grid.toRows)
private def box17503_15_gram2096_run24 : Option (Grid 11) := box17503_15_gram2096_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2096_run24_eq : (box17503_15_gram2096_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a1a041849040989276)) = box17503_15_gram2096_run24 := by decide +kernel

private theorem box17503_15_gram2096_run : box17503_15_gram2095_left.bind (run row17503Orientation.signs 32 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a850a8918487a3a94384a140a1a381a081) = box17503_15_gram2096_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a850a8918487a3a94384a140a1a381a081 box17503_15_gram2096_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a8 box17503_15_gram2096_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8 box17503_15_gram2096_run16_eq (box17503_15_gram2096_run24_eq)))

def box17503_15_gram2096 : Tree 11 := .close 32 0x9084905250a140a1a0418490409892769285905292a1725182a021a097a895a8a94397a175a14381a251215093a851a850a8918487a3a94384a140a1a381a081
private theorem box17503_15_gram2096_checked : box17503_15_gram2096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2095_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2096_run (by decide +kernel)

private def box17503_15_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2095_right.bind (run row17503Orientation.signs 8 0xa04140989052928582a095a8a943a251215093a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2097_run0 : Option (Grid 11) := box17503_15_gram2097_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2097_run0_eq : (box17503_15_gram2095_right.bind (run row17503Orientation.signs 8 0xa04140989052928582a095a8a943a251215093a851a850a8a94384a1a381a081)) = box17503_15_gram2097_run0 := by decide +kernel

private def box17503_15_gram2097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2097_run0.bind (run row17503Orientation.signs 8 0xa04140989052928582a095a8a943a251))).map Grid.toRows)
private def box17503_15_gram2097_run8 : Option (Grid 11) := box17503_15_gram2097_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2097_run8_eq : (box17503_15_gram2097_run0.bind (run row17503Orientation.signs 8 0xa04140989052928582a095a8a943a251)) = box17503_15_gram2097_run8 := by decide +kernel

private theorem box17503_15_gram2097_run : box17503_15_gram2095_right.bind (run row17503Orientation.signs 16 0xa04140989052928582a095a8a943a251215093a851a850a8a94384a1a381a081) = box17503_15_gram2097_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa04140989052928582a095a8a943a251215093a851a850a8a94384a1a381a081 box17503_15_gram2097_run0_eq (box17503_15_gram2097_run8_eq)

def box17503_15_gram2097 : Tree 11 := .close 16 0xa04140989052928582a095a8a943a251215093a851a850a8a94384a1a381a081
private theorem box17503_15_gram2097_checked : box17503_15_gram2097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2095_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2097_run (by decide +kernel)

def box17503_15_gram2095 : Tree 11 := .split 12 0x954393a8a94393a854a14381a94153a851a8918384a1a381 8 10 (-47612569446528) box17503_15_gram2096 box17503_15_gram2097
private theorem box17503_15_gram2095_checked : box17503_15_gram2095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2091_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2095_run box17503_15_gram2095_left_eq box17503_15_gram2095_right_eq box17503_15_gram2096_checked box17503_15_gram2097_checked

def box17503_15_gram2091 : Tree 11 := .split 11 0x938190a4918487a3918384a140a1a3819381a0818031 1 10 (121284412105608) box17503_15_gram2092 box17503_15_gram2095
private theorem box17503_15_gram2091_checked : box17503_15_gram2091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2090_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2091_run box17503_15_gram2091_left_eq box17503_15_gram2091_right_eq box17503_15_gram2092_checked box17503_15_gram2095_checked

private def box17503_15_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2090_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031))).map Grid.toRows)
private def box17503_15_gram2098_run0 : Option (Grid 11) := box17503_15_gram2098_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2098_run0_eq : (box17503_15_gram2090_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031)) = box17503_15_gram2098_run0 := by decide +kernel

private theorem box17503_15_gram2098_run : box17503_15_gram2090_right.bind (run row17503Orientation.signs 6 0x938191a890a440a1a0818031) = box17503_15_gram2098_run0 :=
  box17503_15_gram2098_run0_eq

private def box17503_15_gram2098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2098_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2098_left : Option (Grid 11) := box17503_15_gram2098_leftRows.map Grid.ofRows
private theorem box17503_15_gram2098_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2098_run0 0 0 1 10 (121284412105608) false = box17503_15_gram2098_left := by decide +kernel

private def box17503_15_gram2098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2098_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2098_right : Option (Grid 11) := box17503_15_gram2098_rightRows.map Grid.ofRows
private theorem box17503_15_gram2098_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2098_run0 0 0 1 10 (121284412105608) true = box17503_15_gram2098_right := by decide +kernel

private def box17503_15_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2098_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183954393a854a14381a94153a851a8918484a1a381))).map Grid.toRows)
private def box17503_15_gram2099_run0 : Option (Grid 11) := box17503_15_gram2099_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2099_run0_eq : (box17503_15_gram2098_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183954393a854a14381a94153a851a8918484a1a381)) = box17503_15_gram2099_run0 := by decide +kernel

private def box17503_15_gram2099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2099_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183954393a8))).map Grid.toRows)
private def box17503_15_gram2099_run8 : Option (Grid 11) := box17503_15_gram2099_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2099_run8_eq : (box17503_15_gram2099_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a9419183954393a8)) = box17503_15_gram2099_run8 := by decide +kernel

private theorem box17503_15_gram2099_run : box17503_15_gram2098_left.bind (run row17503Orientation.signs 16 0x93a8a941918393a8a9419183954393a854a14381a94153a851a8918484a1a381) = box17503_15_gram2099_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a941918393a8a9419183954393a854a14381a94153a851a8918484a1a381 box17503_15_gram2099_run0_eq (box17503_15_gram2099_run8_eq)

private def box17503_15_gram2099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2099_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2099_left : Option (Grid 11) := box17503_15_gram2099_leftRows.map Grid.ofRows
private theorem box17503_15_gram2099_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2099_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2099_left := by decide +kernel

private def box17503_15_gram2099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2099_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2099_right : Option (Grid 11) := box17503_15_gram2099_rightRows.map Grid.ofRows
private theorem box17503_15_gram2099_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2099_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2099_right := by decide +kernel

private def box17503_15_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2099_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251215093a851a850a8918484a1a381a081))).map Grid.toRows)
private def box17503_15_gram2100_run0 : Option (Grid 11) := box17503_15_gram2100_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2100_run0_eq : (box17503_15_gram2099_left.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251215093a851a850a8918484a1a381a081)) = box17503_15_gram2100_run0 := by decide +kernel

private def box17503_15_gram2100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2100_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251))).map Grid.toRows)
private def box17503_15_gram2100_run8 : Option (Grid 11) := box17503_15_gram2100_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2100_run8_eq : (box17503_15_gram2100_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251)) = box17503_15_gram2100_run8 := by decide +kernel

private def box17503_15_gram2100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2100_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098))).map Grid.toRows)
private def box17503_15_gram2100_run16 : Option (Grid 11) := box17503_15_gram2100_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2100_run16_eq : (box17503_15_gram2100_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a25121a08490a94050a890a140a1a0414098)) = box17503_15_gram2100_run16 := by decide +kernel

private def box17503_15_gram2100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2100_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a251))).map Grid.toRows)
private def box17503_15_gram2100_run24 : Option (Grid 11) := box17503_15_gram2100_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2100_run24_eq : (box17503_15_gram2100_run16.bind (run row17503Orientation.signs 4 0x8094905292a1a251)) = box17503_15_gram2100_run24 := by decide +kernel

private theorem box17503_15_gram2100_run : box17503_15_gram2099_left.bind (run row17503Orientation.signs 28 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251215093a851a850a8918484a1a381a081) = box17503_15_gram2100_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251215093a851a850a8918484a1a381a081 box17503_15_gram2100_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251 box17503_15_gram2100_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905292a1a25121a08490a94050a890a140a1a0414098 box17503_15_gram2100_run16_eq (box17503_15_gram2100_run24_eq)))

def box17503_15_gram2100 : Tree 11 := .close 28 0x8094905292a1a25121a08490a94050a890a140a1a0414098905292a1a25121a095a8a9434381a251215093a851a850a8918484a1a381a081
private theorem box17503_15_gram2100_checked : box17503_15_gram2100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2099_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2100_run (by decide +kernel)

private def box17503_15_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2099_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a941215093a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2101_run0 : Option (Grid 11) := box17503_15_gram2101_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2101_run0_eq : (box17503_15_gram2099_right.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a941215093a851a850a89184918384a1a381a081)) = box17503_15_gram2101_run0 := by decide +kernel

private def box17503_15_gram2101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2101_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a9412150))).map Grid.toRows)
private def box17503_15_gram2101_run8 : Option (Grid 11) := box17503_15_gram2101_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2101_run8_eq : (box17503_15_gram2101_run0.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a9412150)) = box17503_15_gram2101_run8 := by decide +kernel

private def box17503_15_gram2101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2101_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052))).map Grid.toRows)
private def box17503_15_gram2101_run16 : Option (Grid 11) := box17503_15_gram2101_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2101_run16_eq : (box17503_15_gram2101_run8.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052)) = box17503_15_gram2101_run16 := by decide +kernel

private def box17503_15_gram2101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2101_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1))).map Grid.toRows)
private def box17503_15_gram2101_run24 : Option (Grid 11) := box17503_15_gram2101_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2101_run24_eq : (box17503_15_gram2101_run16.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1)) = box17503_15_gram2101_run24 := by decide +kernel

private def box17503_15_gram2101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2101_run24.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a0))).map Grid.toRows)
private def box17503_15_gram2101_run32 : Option (Grid 11) := box17503_15_gram2101_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2101_run32_eq : (box17503_15_gram2101_run24.bind (run row17503Orientation.signs 8 0x8094905292a150a140a1a251a04121a0)) = box17503_15_gram2101_run32 := by decide +kernel

private theorem box17503_15_gram2101_run : box17503_15_gram2099_right.bind (run row17503Orientation.signs 40 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a941215093a851a850a89184918384a1a381a081) = box17503_15_gram2101_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a941215093a851a850a89184918384a1a381a081 box17503_15_gram2101_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a9412150 box17503_15_gram2101_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052 box17503_15_gram2101_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1 box17503_15_gram2101_run24_eq (box17503_15_gram2101_run32_eq))))

def box17503_15_gram2101 : Tree 11 := .close 40 0x8094905292a150a140a1a251a04121a08490a94095a84098a285905290a140a1a04182a0a98095a84098a28592859052a94182a095a8918392a1a251a941215093a851a850a89184918384a1a381a081
private theorem box17503_15_gram2101_checked : box17503_15_gram2101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2099_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2101_run (by decide +kernel)

def box17503_15_gram2099 : Tree 11 := .split 16 0x93a8a941918393a8a9419183954393a854a14381a94153a851a8918484a1a381 8 10 (-47612569446528) box17503_15_gram2100 box17503_15_gram2101
private theorem box17503_15_gram2099_checked : box17503_15_gram2099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2098_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2099_run box17503_15_gram2099_left_eq box17503_15_gram2099_right_eq box17503_15_gram2100_checked box17503_15_gram2101_checked

private def box17503_15_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2098_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a1438193a853a851a884a1a381a941))).map Grid.toRows)
private def box17503_15_gram2102_run0 : Option (Grid 11) := box17503_15_gram2102_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2102_run0_eq : (box17503_15_gram2098_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a1438193a853a851a884a1a381a941)) = box17503_15_gram2102_run0 := by decide +kernel

private def box17503_15_gram2102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2102_run0.bind (run row17503Orientation.signs 5 0x93a8a94393a8a9439543))).map Grid.toRows)
private def box17503_15_gram2102_run8 : Option (Grid 11) := box17503_15_gram2102_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2102_run8_eq : (box17503_15_gram2102_run0.bind (run row17503Orientation.signs 5 0x93a8a94393a8a9439543)) = box17503_15_gram2102_run8 := by decide +kernel

private theorem box17503_15_gram2102_run : box17503_15_gram2098_right.bind (run row17503Orientation.signs 13 0x93a8a94393a8a943954354a1438193a853a851a884a1a381a941) = box17503_15_gram2102_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a94393a8a943954354a1438193a853a851a884a1a381a941 box17503_15_gram2102_run0_eq (box17503_15_gram2102_run8_eq)

private def box17503_15_gram2102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2102_run8 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2102_left : Option (Grid 11) := box17503_15_gram2102_leftRows.map Grid.ofRows
private theorem box17503_15_gram2102_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2102_run8 0 0 8 10 (-47612569446528) false = box17503_15_gram2102_left := by decide +kernel

private def box17503_15_gram2102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2102_run8 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2102_right : Option (Grid 11) := box17503_15_gram2102_rightRows.map Grid.ofRows
private theorem box17503_15_gram2102_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2102_run8 0 0 8 10 (-47612569446528) true = box17503_15_gram2102_right := by decide +kernel

private def box17503_15_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2102_left.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a890a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2103_run0 : Option (Grid 11) := box17503_15_gram2103_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run0_eq : (box17503_15_gram2102_left.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a890a850a89184a94384a140a1a381a081)) = box17503_15_gram2103_run0 := by decide +kernel

private def box17503_15_gram2103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram2103_run8 : Option (Grid 11) := box17503_15_gram2103_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run8_eq : (box17503_15_gram2103_run0.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a8)) = box17503_15_gram2103_run8 := by decide +kernel

private def box17503_15_gram2103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a943))).map Grid.toRows)
private def box17503_15_gram2103_run16 : Option (Grid 11) := box17503_15_gram2103_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run16_eq : (box17503_15_gram2103_run8.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a943)) = box17503_15_gram2103_run16 := by decide +kernel

private def box17503_15_gram2103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run16.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943))).map Grid.toRows)
private def box17503_15_gram2103_run24 : Option (Grid 11) := box17503_15_gram2103_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run24_eq : (box17503_15_gram2103_run16.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943)) = box17503_15_gram2103_run24 := by decide +kernel

private def box17503_15_gram2103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run24.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1))).map Grid.toRows)
private def box17503_15_gram2103_run32 : Option (Grid 11) := box17503_15_gram2103_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run32_eq : (box17503_15_gram2103_run24.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1)) = box17503_15_gram2103_run32 := by decide +kernel

private def box17503_15_gram2103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run32.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980))).map Grid.toRows)
private def box17503_15_gram2103_run40 : Option (Grid 11) := box17503_15_gram2103_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run40_eq : (box17503_15_gram2103_run32.bind (run row17503Orientation.signs 8 0x5043509292a190a150a1a251a941a04121a0a980)) = box17503_15_gram2103_run40 := by decide +kernel

private def box17503_15_gram2103_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2103_run40.bind (run row17503Orientation.signs 2 0x50435092))).map Grid.toRows)
private def box17503_15_gram2103_run48 : Option (Grid 11) := box17503_15_gram2103_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2103_run48_eq : (box17503_15_gram2103_run40.bind (run row17503Orientation.signs 2 0x50435092)) = box17503_15_gram2103_run48 := by decide +kernel

private theorem box17503_15_gram2103_run : box17503_15_gram2102_left.bind (run row17503Orientation.signs 50 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a890a850a89184a94384a140a1a381a081) = box17503_15_gram2103_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a890a850a89184a94384a140a1a381a081 box17503_15_gram2103_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a8 box17503_15_gram2103_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a943 box17503_15_gram2103_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943 box17503_15_gram2103_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1 box17503_15_gram2103_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x5043509292a190a150a1a251a941a04121a0a980 box17503_15_gram2103_run40_eq (box17503_15_gram2103_run48_eq))))))

def box17503_15_gram2103 : Tree 11 := .close 50 0x5043509292a190a150a1a251a941a04121a0a980918091304310409891849084905250a1a251a04121a0849095a840989285a943905292a1a25182a021a095a893a8a9434381a2515031215093a853a891a851a890a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2103_checked : box17503_15_gram2103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2102_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2103_run (by decide +kernel)

private def box17503_15_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2102_right.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a890a850a89184a94384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2104_run0 : Option (Grid 11) := box17503_15_gram2104_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2104_run0_eq : (box17503_15_gram2102_right.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a890a850a89184a94384a140a1a381a081)) = box17503_15_gram2104_run0 := by decide +kernel

private def box17503_15_gram2104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2104_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a8))).map Grid.toRows)
private def box17503_15_gram2104_run8 : Option (Grid 11) := box17503_15_gram2104_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2104_run8_eq : (box17503_15_gram2104_run0.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a8)) = box17503_15_gram2104_run8 := by decide +kernel

private def box17503_15_gram2104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2104_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a943))).map Grid.toRows)
private def box17503_15_gram2104_run16 : Option (Grid 11) := box17503_15_gram2104_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2104_run16_eq : (box17503_15_gram2104_run8.bind (run row17503Orientation.signs 8 0x8430431040988094905292a150a140a1a941a0418490913095a84098a943)) = box17503_15_gram2104_run16 := by decide +kernel

private def box17503_15_gram2104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2104_run16.bind (run row17503Orientation.signs 7 0x8430431040988094905292a150a1))).map Grid.toRows)
private def box17503_15_gram2104_run24 : Option (Grid 11) := box17503_15_gram2104_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2104_run24_eq : (box17503_15_gram2104_run16.bind (run row17503Orientation.signs 7 0x8430431040988094905292a150a1)) = box17503_15_gram2104_run24 := by decide +kernel

private theorem box17503_15_gram2104_run : box17503_15_gram2102_right.bind (run row17503Orientation.signs 31 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a890a850a89184a94384a140a1a381a081) = box17503_15_gram2104_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a890a850a89184a94384a140a1a381a081 box17503_15_gram2104_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a8 box17503_15_gram2104_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8430431040988094905292a150a140a1a941a0418490913095a84098a943 box17503_15_gram2104_run16_eq (box17503_15_gram2104_run24_eq)))

def box17503_15_gram2104 : Tree 11 := .close 31 0x8430431040988094905292a150a140a1a941a0418490913095a84098a9439043905292a1a251215095a893a851a890a850a89184a94384a140a1a381a081
private theorem box17503_15_gram2104_checked : box17503_15_gram2104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2102_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2104_run (by decide +kernel)

def box17503_15_gram2102 : Tree 11 := .split 13 0x93a8a94393a8a943954354a1438193a853a851a884a1a381a941 8 10 (-47612569446528) box17503_15_gram2103 box17503_15_gram2104
private theorem box17503_15_gram2102_checked : box17503_15_gram2102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2098_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2102_run box17503_15_gram2102_left_eq box17503_15_gram2102_right_eq box17503_15_gram2103_checked box17503_15_gram2104_checked

def box17503_15_gram2098 : Tree 11 := .split 6 0x938191a890a440a1a0818031 1 10 (121284412105608) box17503_15_gram2099 box17503_15_gram2102
private theorem box17503_15_gram2098_checked : box17503_15_gram2098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2090_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2098_run box17503_15_gram2098_left_eq box17503_15_gram2098_right_eq box17503_15_gram2099_checked box17503_15_gram2102_checked

def box17503_15_gram2090 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram2091 box17503_15_gram2098
private theorem box17503_15_gram2090_checked : box17503_15_gram2090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2089_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2090_run box17503_15_gram2090_left_eq box17503_15_gram2090_right_eq box17503_15_gram2091_checked box17503_15_gram2098_checked

private theorem box17503_15_gram2105_run : box17503_15_gram2089_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2089_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2089_right

private def box17503_15_gram2105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2089_right 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2105_left : Option (Grid 11) := box17503_15_gram2105_leftRows.map Grid.ofRows
private theorem box17503_15_gram2105_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2089_right 0 0 1 8 (189161105121101) false = box17503_15_gram2105_left := by decide +kernel

private def box17503_15_gram2105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2089_right 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2105_right : Option (Grid 11) := box17503_15_gram2105_rightRows.map Grid.ofRows
private theorem box17503_15_gram2105_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2089_right 0 0 1 8 (189161105121101) true = box17503_15_gram2105_right := by decide +kernel

private def box17503_15_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2105_left.bind (run row17503Orientation.signs 8 0x93819031918487a3918384a1a38193818031))).map Grid.toRows)
private def box17503_15_gram2106_run0 : Option (Grid 11) := box17503_15_gram2106_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2106_run0_eq : (box17503_15_gram2105_left.bind (run row17503Orientation.signs 8 0x93819031918487a3918384a1a38193818031)) = box17503_15_gram2106_run0 := by decide +kernel

private def box17503_15_gram2106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2106_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_15_gram2106_run8 : Option (Grid 11) := box17503_15_gram2106_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2106_run8_eq : (box17503_15_gram2106_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram2106_run8 := by decide +kernel

private theorem box17503_15_gram2106_run : box17503_15_gram2105_left.bind (run row17503Orientation.signs 9 0x93819031918487a3918384a1a38193818031) = box17503_15_gram2106_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93819031918487a3918384a1a38193818031 box17503_15_gram2106_run0_eq (box17503_15_gram2106_run8_eq)

private def box17503_15_gram2106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2106_run8 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2106_left : Option (Grid 11) := box17503_15_gram2106_leftRows.map Grid.ofRows
private theorem box17503_15_gram2106_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2106_run8 0 0 1 10 (121284412105608) false = box17503_15_gram2106_left := by decide +kernel

private def box17503_15_gram2106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2106_run8 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2106_right : Option (Grid 11) := box17503_15_gram2106_rightRows.map Grid.ofRows
private theorem box17503_15_gram2106_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2106_run8 0 0 1 10 (121284412105608) true = box17503_15_gram2106_right := by decide +kernel

private def box17503_15_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2106_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a1a94151a89184918387a184a1a381))).map Grid.toRows)
private def box17503_15_gram2107_run0 : Option (Grid 11) := box17503_15_gram2107_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2107_run0_eq : (box17503_15_gram2106_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a1a94151a89184918387a184a1a381)) = box17503_15_gram2107_run0 := by decide +kernel

private def box17503_15_gram2107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2107_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8))).map Grid.toRows)
private def box17503_15_gram2107_run8 : Option (Grid 11) := box17503_15_gram2107_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2107_run8_eq : (box17503_15_gram2107_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8)) = box17503_15_gram2107_run8 := by decide +kernel

private theorem box17503_15_gram2107_run : box17503_15_gram2106_left.bind (run row17503Orientation.signs 12 0x93a8a941918393a854a1a94151a89184918387a184a1a381) = box17503_15_gram2107_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a941918393a854a1a94151a89184918387a184a1a381 box17503_15_gram2107_run0_eq (box17503_15_gram2107_run8_eq)

private def box17503_15_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2107_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2107_left : Option (Grid 11) := box17503_15_gram2107_leftRows.map Grid.ofRows
private theorem box17503_15_gram2107_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2107_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2107_left := by decide +kernel

private def box17503_15_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2107_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2107_right : Option (Grid 11) := box17503_15_gram2107_rightRows.map Grid.ofRows
private theorem box17503_15_gram2107_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2107_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2107_right := by decide +kernel

private def box17503_15_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2107_left.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2108_run0 : Option (Grid 11) := box17503_15_gram2108_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2108_run0_eq : (box17503_15_gram2107_left.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a851a850a89184918384a140a1a381a081)) = box17503_15_gram2108_run0 := by decide +kernel

private def box17503_15_gram2108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2108_run0.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a8))).map Grid.toRows)
private def box17503_15_gram2108_run8 : Option (Grid 11) := box17503_15_gram2108_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2108_run8_eq : (box17503_15_gram2108_run0.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a8)) = box17503_15_gram2108_run8 := by decide +kernel

private def box17503_15_gram2108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2108_run8.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a8))).map Grid.toRows)
private def box17503_15_gram2108_run16 : Option (Grid 11) := box17503_15_gram2108_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2108_run16_eq : (box17503_15_gram2108_run8.bind (run row17503Orientation.signs 8 0x80949052927692859543725182a097a893a8)) = box17503_15_gram2108_run16 := by decide +kernel

private def box17503_15_gram2108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2108_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram2108_run24 : Option (Grid 11) := box17503_15_gram2108_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2108_run24_eq : (box17503_15_gram2108_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram2108_run24 := by decide +kernel

private theorem box17503_15_gram2108_run : box17503_15_gram2107_left.bind (run row17503Orientation.signs 25 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a851a850a89184918384a140a1a381a081) = box17503_15_gram2108_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a851a850a89184918384a140a1a381a081 box17503_15_gram2108_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a8 box17503_15_gram2108_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80949052927692859543725182a097a893a8 box17503_15_gram2108_run16_eq (box17503_15_gram2108_run24_eq)))

def box17503_15_gram2108 : Tree 11 := .close 25 0x80949052927692859543725182a097a893a875a154a14381a251a941215095a853a851a850a89184918384a140a1a381a081
private theorem box17503_15_gram2108_checked : box17503_15_gram2108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2107_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2108_run (by decide +kernel)

private def box17503_15_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2107_right.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a850a89184918387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2109_run0 : Option (Grid 11) := box17503_15_gram2109_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run0_eq : (box17503_15_gram2107_right.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a850a89184918387a184a140a1a381a081)) = box17503_15_gram2109_run0 := by decide +kernel

private def box17503_15_gram2109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a8))).map Grid.toRows)
private def box17503_15_gram2109_run8 : Option (Grid 11) := box17503_15_gram2109_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run8_eq : (box17503_15_gram2109_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a8)) = box17503_15_gram2109_run8 := by decide +kernel

private def box17503_15_gram2109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a1))).map Grid.toRows)
private def box17503_15_gram2109_run16 : Option (Grid 11) := box17503_15_gram2109_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run16_eq : (box17503_15_gram2109_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a1)) = box17503_15_gram2109_run16 := by decide +kernel

private def box17503_15_gram2109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543))).map Grid.toRows)
private def box17503_15_gram2109_run24 : Option (Grid 11) := box17503_15_gram2109_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run24_eq : (box17503_15_gram2109_run16.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543)) = box17503_15_gram2109_run24 := by decide +kernel

private def box17503_15_gram2109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a251))).map Grid.toRows)
private def box17503_15_gram2109_run32 : Option (Grid 11) := box17503_15_gram2109_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run32_eq : (box17503_15_gram2109_run24.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a251)) = box17503_15_gram2109_run32 := by decide +kernel

private def box17503_15_gram2109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072))).map Grid.toRows)
private def box17503_15_gram2109_run40 : Option (Grid 11) := box17503_15_gram2109_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run40_eq : (box17503_15_gram2109_run32.bind (run row17503Orientation.signs 8 0x9084905250a140a19251a04184909580954090a840989062927692856072)) = box17503_15_gram2109_run40 := by decide +kernel

private def box17503_15_gram2109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2109_run40.bind (run row17503Orientation.signs 7 0x9084905250a140a19251a0418490))).map Grid.toRows)
private def box17503_15_gram2109_run48 : Option (Grid 11) := box17503_15_gram2109_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2109_run48_eq : (box17503_15_gram2109_run40.bind (run row17503Orientation.signs 7 0x9084905250a140a19251a0418490)) = box17503_15_gram2109_run48 := by decide +kernel

private theorem box17503_15_gram2109_run : box17503_15_gram2107_right.bind (run row17503Orientation.signs 55 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a850a89184918387a184a140a1a381a081) = box17503_15_gram2109_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a850a89184918387a184a140a1a381a081 box17503_15_gram2109_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a8 box17503_15_gram2109_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a1 box17503_15_gram2109_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543 box17503_15_gram2109_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a251 box17503_15_gram2109_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x9084905250a140a19251a04184909580954090a840989062927692856072 box17503_15_gram2109_run40_eq (box17503_15_gram2109_run48_eq))))))

def box17503_15_gram2109 : Tree 11 := .close 55 0x9084905250a140a19251a04184909580954090a840989062927692856072725182a0213097a8729692853254a2514251a94182a0213097a8325491839543a2514251a941213093a83254918375a154a143814251a94193a853a851a870a850a89184918387a184a140a1a381a081
private theorem box17503_15_gram2109_checked : box17503_15_gram2109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2107_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2109_run (by decide +kernel)

def box17503_15_gram2107 : Tree 11 := .split 12 0x93a8a941918393a854a1a94151a89184918387a184a1a381 8 10 (-35333929003348) box17503_15_gram2108 box17503_15_gram2109
private theorem box17503_15_gram2107_checked : box17503_15_gram2107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2106_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2107_run box17503_15_gram2107_left_eq box17503_15_gram2107_right_eq box17503_15_gram2108_checked box17503_15_gram2109_checked

private def box17503_15_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2106_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419184918384a1a381))).map Grid.toRows)
private def box17503_15_gram2110_run0 : Option (Grid 11) := box17503_15_gram2110_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2110_run0_eq : (box17503_15_gram2106_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a9419184918384a1a381)) = box17503_15_gram2110_run0 := by decide +kernel

private def box17503_15_gram2110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2110_run0.bind (run row17503Orientation.signs 5 0x918393a8a941918393a8))).map Grid.toRows)
private def box17503_15_gram2110_run8 : Option (Grid 11) := box17503_15_gram2110_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2110_run8_eq : (box17503_15_gram2110_run0.bind (run row17503Orientation.signs 5 0x918393a8a941918393a8)) = box17503_15_gram2110_run8 := by decide +kernel

private theorem box17503_15_gram2110_run : box17503_15_gram2106_right.bind (run row17503Orientation.signs 13 0x918393a8a941918393a8a941918393a8a9419184918384a1a381) = box17503_15_gram2110_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393a8a941918393a8a941918393a8a9419184918384a1a381 box17503_15_gram2110_run0_eq (box17503_15_gram2110_run8_eq)

private def box17503_15_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2110_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2110_left : Option (Grid 11) := box17503_15_gram2110_leftRows.map Grid.ofRows
private theorem box17503_15_gram2110_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2110_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2110_left := by decide +kernel

private def box17503_15_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2110_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2110_right : Option (Grid 11) := box17503_15_gram2110_rightRows.map Grid.ofRows
private theorem box17503_15_gram2110_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2110_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2110_right := by decide +kernel

private def box17503_15_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2110_left.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251a941215053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_15_gram2111_run0 : Option (Grid 11) := box17503_15_gram2111_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2111_run0_eq : (box17503_15_gram2110_left.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251a941215053a851a850a8918484a1a081)) = box17503_15_gram2111_run0 := by decide +kernel

private def box17503_15_gram2111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2111_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251))).map Grid.toRows)
private def box17503_15_gram2111_run8 : Option (Grid 11) := box17503_15_gram2111_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2111_run8_eq : (box17503_15_gram2111_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251)) = box17503_15_gram2111_run8 := by decide +kernel

private def box17503_15_gram2111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2111_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052))).map Grid.toRows)
private def box17503_15_gram2111_run16 : Option (Grid 11) := box17503_15_gram2111_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2111_run16_eq : (box17503_15_gram2111_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a0419580409850929052)) = box17503_15_gram2111_run16 := by decide +kernel

private theorem box17503_15_gram2111_run : box17503_15_gram2110_left.bind (run row17503Orientation.signs 24 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251a941215053a851a850a8918484a1a081) = box17503_15_gram2111_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251a941215053a851a850a8918484a1a081 box17503_15_gram2111_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251 box17503_15_gram2111_run8_eq (box17503_15_gram2111_run16_eq))

def box17503_15_gram2111 : Tree 11 := .close 24 0x905290a150a1a0419580409850929052928582a095a890a8954354a14381a251a941215053a851a850a8918484a1a081
private theorem box17503_15_gram2111_checked : box17503_15_gram2111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2110_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2111_run (by decide +kernel)

private def box17503_15_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2110_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a870a850a8918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2112_run0 : Option (Grid 11) := box17503_15_gram2112_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run0_eq : (box17503_15_gram2110_right.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a870a850a8918487a184a1a381a081a941)) = box17503_15_gram2112_run0 := by decide +kernel

private def box17503_15_gram2112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a8))).map Grid.toRows)
private def box17503_15_gram2112_run8 : Option (Grid 11) := box17503_15_gram2112_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run8_eq : (box17503_15_gram2112_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a8)) = box17503_15_gram2112_run8 := by decide +kernel

private def box17503_15_gram2112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a891839543))).map Grid.toRows)
private def box17503_15_gram2112_run16 : Option (Grid 11) := box17503_15_gram2112_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run16_eq : (box17503_15_gram2112_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a891839543)) = box17503_15_gram2112_run16 := by decide +kernel

private def box17503_15_gram2112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a87296))).map Grid.toRows)
private def box17503_15_gram2112_run24 : Option (Grid 11) := box17503_15_gram2112_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run24_eq : (box17503_15_gram2112_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a87296)) = box17503_15_gram2112_run24 := by decide +kernel

private def box17503_15_gram2112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a941))).map Grid.toRows)
private def box17503_15_gram2112_run32 : Option (Grid 11) := box17503_15_gram2112_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run32_eq : (box17503_15_gram2112_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a941)) = box17503_15_gram2112_run32 := by decide +kernel

private def box17503_15_gram2112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a4))).map Grid.toRows)
private def box17503_15_gram2112_run40 : Option (Grid 11) := box17503_15_gram2112_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run40_eq : (box17503_15_gram2112_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a4)) = box17503_15_gram2112_run40 := by decide +kernel

private def box17503_15_gram2112_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run40.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a980))).map Grid.toRows)
private def box17503_15_gram2112_run48 : Option (Grid 11) := box17503_15_gram2112_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run48_eq : (box17503_15_gram2112_run40.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a980)) = box17503_15_gram2112_run48 := by decide +kernel

private def box17503_15_gram2112_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run48.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a8))).map Grid.toRows)
private def box17503_15_gram2112_run56 : Option (Grid 11) := box17503_15_gram2112_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run56_eq : (box17503_15_gram2112_run48.bind (run row17503Orientation.signs 8 0x905290a150a1a941a041a9809180913095a893a8)) = box17503_15_gram2112_run56 := by decide +kernel

private def box17503_15_gram2112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2112_run56.bind (run row17503Orientation.signs 2 0x905290a1))).map Grid.toRows)
private def box17503_15_gram2112_run64 : Option (Grid 11) := box17503_15_gram2112_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2112_run64_eq : (box17503_15_gram2112_run56.bind (run row17503Orientation.signs 2 0x905290a1)) = box17503_15_gram2112_run64 := by decide +kernel

private theorem box17503_15_gram2112_run : box17503_15_gram2110_right.bind (run row17503Orientation.signs 66 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a870a850a8918487a184a1a381a081a941) = box17503_15_gram2112_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a870a850a8918487a184a1a381a081a941 box17503_15_gram2112_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a8 box17503_15_gram2112_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a891839543 box17503_15_gram2112_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a87296 box17503_15_gram2112_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a941 box17503_15_gram2112_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a4 box17503_15_gram2112_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a980 box17503_15_gram2112_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x905290a150a1a941a041a9809180913095a893a8 box17503_15_gram2112_run56_eq (box17503_15_gram2112_run64_eq))))))))

def box17503_15_gram2112 : Tree 11 := .close 66 0x905290a150a1a941a041a9809180913095a893a890a84098928591a490629251a941a98095a891a460729062a941a980729691a460729062a98097a8729660729062a94197a8729691836072a94197a893a8729692859183a94182a097a893a89183954354a14381a251a941215093a853a851a870a850a8918487a184a1a381a081a941
private theorem box17503_15_gram2112_checked : box17503_15_gram2112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2110_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2112_run (by decide +kernel)

def box17503_15_gram2110 : Tree 11 := .split 13 0x918393a8a941918393a8a941918393a8a9419184918384a1a381 8 10 (-35333929003348) box17503_15_gram2111 box17503_15_gram2112
private theorem box17503_15_gram2110_checked : box17503_15_gram2110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2106_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2110_run box17503_15_gram2110_left_eq box17503_15_gram2110_right_eq box17503_15_gram2111_checked box17503_15_gram2112_checked

def box17503_15_gram2106 : Tree 11 := .split 9 0x93819031918487a3918384a1a38193818031 1 10 (121284412105608) box17503_15_gram2107 box17503_15_gram2110
private theorem box17503_15_gram2106_checked : box17503_15_gram2106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2105_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2106_run box17503_15_gram2106_left_eq box17503_15_gram2106_right_eq box17503_15_gram2107_checked box17503_15_gram2110_checked

private def box17503_15_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2105_right.bind (run row17503Orientation.signs 5 0x9381904191a840a18031))).map Grid.toRows)
private def box17503_15_gram2113_run0 : Option (Grid 11) := box17503_15_gram2113_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2113_run0_eq : (box17503_15_gram2105_right.bind (run row17503Orientation.signs 5 0x9381904191a840a18031)) = box17503_15_gram2113_run0 := by decide +kernel

private theorem box17503_15_gram2113_run : box17503_15_gram2105_right.bind (run row17503Orientation.signs 5 0x9381904191a840a18031) = box17503_15_gram2113_run0 :=
  box17503_15_gram2113_run0_eq

private def box17503_15_gram2113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2113_run0 0 0 1 10 (121284412105608) false).map Grid.toRows)
private def box17503_15_gram2113_left : Option (Grid 11) := box17503_15_gram2113_leftRows.map Grid.ofRows
private theorem box17503_15_gram2113_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2113_run0 0 0 1 10 (121284412105608) false = box17503_15_gram2113_left := by decide +kernel

private def box17503_15_gram2113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2113_run0 0 0 1 10 (121284412105608) true).map Grid.toRows)
private def box17503_15_gram2113_right : Option (Grid 11) := box17503_15_gram2113_rightRows.map Grid.ofRows
private theorem box17503_15_gram2113_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2113_run0 0 0 1 10 (121284412105608) true = box17503_15_gram2113_right := by decide +kernel

private def box17503_15_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2113_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918484a1a381))).map Grid.toRows)
private def box17503_15_gram2114_run0 : Option (Grid 11) := box17503_15_gram2114_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2114_run0_eq : (box17503_15_gram2113_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8a941918484a1a381)) = box17503_15_gram2114_run0 := by decide +kernel

private def box17503_15_gram2114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2114_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_15_gram2114_run8 : Option (Grid 11) := box17503_15_gram2114_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2114_run8_eq : (box17503_15_gram2114_run0.bind (run row17503Orientation.signs 6 0x93a8a941918393a8a9419183)) = box17503_15_gram2114_run8 := by decide +kernel

private theorem box17503_15_gram2114_run : box17503_15_gram2113_left.bind (run row17503Orientation.signs 14 0x93a8a941918393a8a941918393a8a941918393a8a941918484a1a381) = box17503_15_gram2114_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a941918393a8a941918393a8a941918393a8a941918484a1a381 box17503_15_gram2114_run0_eq (box17503_15_gram2114_run8_eq)

private def box17503_15_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2114_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2114_left : Option (Grid 11) := box17503_15_gram2114_leftRows.map Grid.ofRows
private theorem box17503_15_gram2114_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2114_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2114_left := by decide +kernel

private def box17503_15_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2114_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2114_right : Option (Grid 11) := box17503_15_gram2114_rightRows.map Grid.ofRows
private theorem box17503_15_gram2114_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2114_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2114_right := by decide +kernel

private def box17503_15_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2114_left.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2115_run0 : Option (Grid 11) := box17503_15_gram2115_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2115_run0_eq : (box17503_15_gram2114_left.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081)) = box17503_15_gram2115_run0 := by decide +kernel

private def box17503_15_gram2115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2115_run0.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8))).map Grid.toRows)
private def box17503_15_gram2115_run8 : Option (Grid 11) := box17503_15_gram2115_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2115_run8_eq : (box17503_15_gram2115_run0.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8)) = box17503_15_gram2115_run8 := by decide +kernel

private def box17503_15_gram2115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2115_run8.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a891839543))).map Grid.toRows)
private def box17503_15_gram2115_run16 : Option (Grid 11) := box17503_15_gram2115_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2115_run16_eq : (box17503_15_gram2115_run8.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a891839543)) = box17503_15_gram2115_run16 := by decide +kernel

private def box17503_15_gram2115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2115_run16.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8))).map Grid.toRows)
private def box17503_15_gram2115_run24 : Option (Grid 11) := box17503_15_gram2115_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2115_run24_eq : (box17503_15_gram2115_run16.bind (run row17503Orientation.signs 8 0x843043104098905250a140a1a041849095a890a8)) = box17503_15_gram2115_run24 := by decide +kernel

private def box17503_15_gram2115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2115_run24.bind (run row17503Orientation.signs 2 0x84304310))).map Grid.toRows)
private def box17503_15_gram2115_run32 : Option (Grid 11) := box17503_15_gram2115_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2115_run32_eq : (box17503_15_gram2115_run24.bind (run row17503Orientation.signs 2 0x84304310)) = box17503_15_gram2115_run32 := by decide +kernel

private theorem box17503_15_gram2115_run : box17503_15_gram2114_left.bind (run row17503Orientation.signs 34 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081) = box17503_15_gram2115_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081 box17503_15_gram2115_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a8 box17503_15_gram2115_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a891839543 box17503_15_gram2115_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x843043104098905250a140a1a041849095a890a8 box17503_15_gram2115_run24_eq (box17503_15_gram2115_run32_eq))))

def box17503_15_gram2115 : Tree 11 := .close 34 0x843043104098905250a140a1a041849095a890a8409892859052a94182a095a89183954354a192a14381a251a941215093a853a851a850a89184918384a140a1a381a081
private theorem box17503_15_gram2115_checked : box17503_15_gram2115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2114_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2115_run (by decide +kernel)

private def box17503_15_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2114_right.bind (run row17503Orientation.signs 4 0x93a854a153a851a8))).map Grid.toRows)
private def box17503_15_gram2116_run0 : Option (Grid 11) := box17503_15_gram2116_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2116_run0_eq : (box17503_15_gram2114_right.bind (run row17503Orientation.signs 4 0x93a854a153a851a8)) = box17503_15_gram2116_run0 := by decide +kernel

private theorem box17503_15_gram2116_run : box17503_15_gram2114_right.bind (run row17503Orientation.signs 4 0x93a854a153a851a8) = box17503_15_gram2116_run0 :=
  box17503_15_gram2116_run0_eq

private def box17503_15_gram2116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2116_run0 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram2116_left : Option (Grid 11) := box17503_15_gram2116_leftRows.map Grid.ofRows
private theorem box17503_15_gram2116_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2116_run0 0 0 1 8 (195128340053689) false = box17503_15_gram2116_left := by decide +kernel

private def box17503_15_gram2116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2116_run0 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram2116_right : Option (Grid 11) := box17503_15_gram2116_rightRows.map Grid.ofRows
private theorem box17503_15_gram2116_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2116_run0 0 0 1 8 (195128340053689) true = box17503_15_gram2116_right := by decide +kernel

private def box17503_15_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2116_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184a943954384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_15_gram2117_run0 : Option (Grid 11) := box17503_15_gram2117_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2117_run0_eq : (box17503_15_gram2116_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184a943954384a1a3814381a08140818031)) = box17503_15_gram2117_run0 := by decide +kernel

private def box17503_15_gram2117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184))).map Grid.toRows)
private def box17503_15_gram2117_run8 : Option (Grid 11) := box17503_15_gram2117_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2117_run8_eq : (box17503_15_gram2117_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184)) = box17503_15_gram2117_run8 := by decide +kernel

private def box17503_15_gram2117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2117_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381))).map Grid.toRows)
private def box17503_15_gram2117_run16 : Option (Grid 11) := box17503_15_gram2117_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2117_run16_eq : (box17503_15_gram2117_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381)) = box17503_15_gram2117_run16 := by decide +kernel

private theorem box17503_15_gram2117_run : box17503_15_gram2116_left.bind (run row17503Orientation.signs 21 0x80944093905292a14381a251215095a893a851a890a850a89184a943954384a1a3814381a08140818031) = box17503_15_gram2117_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80944093905292a14381a251215095a893a851a890a850a89184a943954384a1a3814381a08140818031 box17503_15_gram2117_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905292a14381a251215095a893a851a890a850a89184 box17503_15_gram2117_run8_eq (box17503_15_gram2117_run16_eq))

def box17503_15_gram2117 : Tree 11 := .close 21 0x80944093905292a14381a251215095a893a851a890a850a89184a943954384a1a3814381a08140818031
private theorem box17503_15_gram2117_checked : box17503_15_gram2117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2116_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2117_run (by decide +kernel)

private def box17503_15_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2116_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a891849183a943954384a140a1a3814381a081))).map Grid.toRows)
private def box17503_15_gram2118_run0 : Option (Grid 11) := box17503_15_gram2118_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2118_run0_eq : (box17503_15_gram2116_right.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a891849183a943954384a140a1a3814381a081)) = box17503_15_gram2118_run0 := by decide +kernel

private def box17503_15_gram2118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2118_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184))).map Grid.toRows)
private def box17503_15_gram2118_run8 : Option (Grid 11) := box17503_15_gram2118_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2118_run8_eq : (box17503_15_gram2118_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251215095a893a851a890a850a89184)) = box17503_15_gram2118_run8 := by decide +kernel

private def box17503_15_gram2118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2118_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381))).map Grid.toRows)
private def box17503_15_gram2118_run16 : Option (Grid 11) := box17503_15_gram2118_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2118_run16_eq : (box17503_15_gram2118_run8.bind (run row17503Orientation.signs 5 0x80944093905292a14381)) = box17503_15_gram2118_run16 := by decide +kernel

private theorem box17503_15_gram2118_run : box17503_15_gram2116_right.bind (run row17503Orientation.signs 21 0x80944093905292a14381a251215095a893a851a890a850a891849183a943954384a140a1a3814381a081) = box17503_15_gram2118_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80944093905292a14381a251215095a893a851a890a850a891849183a943954384a140a1a3814381a081 box17503_15_gram2118_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905292a14381a251215095a893a851a890a850a89184 box17503_15_gram2118_run8_eq (box17503_15_gram2118_run16_eq))

def box17503_15_gram2118 : Tree 11 := .close 21 0x80944093905292a14381a251215095a893a851a890a850a891849183a943954384a140a1a3814381a081
private theorem box17503_15_gram2118_checked : box17503_15_gram2118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2116_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2118_run (by decide +kernel)

def box17503_15_gram2116 : Tree 11 := .split 4 0x93a854a153a851a8 1 8 (195128340053689) box17503_15_gram2117 box17503_15_gram2118
private theorem box17503_15_gram2116_checked : box17503_15_gram2116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2114_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2116_run box17503_15_gram2116_left_eq box17503_15_gram2116_right_eq box17503_15_gram2117_checked box17503_15_gram2118_checked

def box17503_15_gram2114 : Tree 11 := .split 14 0x93a8a941918393a8a941918393a8a941918393a8a941918484a1a381 8 10 (-35333929003348) box17503_15_gram2115 box17503_15_gram2116
private theorem box17503_15_gram2114_checked : box17503_15_gram2114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2113_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2114_run box17503_15_gram2114_left_eq box17503_15_gram2114_right_eq box17503_15_gram2115_checked box17503_15_gram2116_checked

private def box17503_15_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2113_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a84381a941918484a1a381))).map Grid.toRows)
private def box17503_15_gram2119_run0 : Option (Grid 11) := box17503_15_gram2119_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2119_run0_eq : (box17503_15_gram2113_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a84381a941918484a1a381)) = box17503_15_gram2119_run0 := by decide +kernel

private def box17503_15_gram2119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2119_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8))).map Grid.toRows)
private def box17503_15_gram2119_run8 : Option (Grid 11) := box17503_15_gram2119_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2119_run8_eq : (box17503_15_gram2119_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8)) = box17503_15_gram2119_run8 := by decide +kernel

private theorem box17503_15_gram2119_run : box17503_15_gram2113_right.bind (run row17503Orientation.signs 12 0x93a8a941918393a8a941918393a84381a941918484a1a381) = box17503_15_gram2119_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a941918393a8a941918393a84381a941918484a1a381 box17503_15_gram2119_run0_eq (box17503_15_gram2119_run8_eq)

private def box17503_15_gram2119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2119_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2119_left : Option (Grid 11) := box17503_15_gram2119_leftRows.map Grid.ofRows
private theorem box17503_15_gram2119_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2119_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2119_left := by decide +kernel

private def box17503_15_gram2119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2119_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2119_right : Option (Grid 11) := box17503_15_gram2119_rightRows.map Grid.ofRows
private theorem box17503_15_gram2119_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2119_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2119_right := by decide +kernel

private def box17503_15_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2119_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098905292a195a8954354a1a251a94153a851a850a89184918384a1a081))).map Grid.toRows)
private def box17503_15_gram2120_run0 : Option (Grid 11) := box17503_15_gram2120_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2120_run0_eq : (box17503_15_gram2119_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098905292a195a8954354a1a251a94153a851a850a89184918384a1a081)) = box17503_15_gram2120_run0 := by decide +kernel

private def box17503_15_gram2120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2120_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098905292a195a8954354a1a251))).map Grid.toRows)
private def box17503_15_gram2120_run8 : Option (Grid 11) := box17503_15_gram2120_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2120_run8_eq : (box17503_15_gram2120_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0414098905292a195a8954354a1a251)) = box17503_15_gram2120_run8 := by decide +kernel

private def box17503_15_gram2120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2120_run8.bind (run row17503Orientation.signs 4 0x8094905250a140a1))).map Grid.toRows)
private def box17503_15_gram2120_run16 : Option (Grid 11) := box17503_15_gram2120_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2120_run16_eq : (box17503_15_gram2120_run8.bind (run row17503Orientation.signs 4 0x8094905250a140a1)) = box17503_15_gram2120_run16 := by decide +kernel

private theorem box17503_15_gram2120_run : box17503_15_gram2119_left.bind (run row17503Orientation.signs 20 0x8094905250a140a1a0414098905292a195a8954354a1a251a94153a851a850a89184918384a1a081) = box17503_15_gram2120_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8094905250a140a1a0414098905292a195a8954354a1a251a94153a851a850a89184918384a1a081 box17503_15_gram2120_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8094905250a140a1a0414098905292a195a8954354a1a251 box17503_15_gram2120_run8_eq (box17503_15_gram2120_run16_eq))

def box17503_15_gram2120 : Tree 11 := .close 20 0x8094905250a140a1a0414098905292a195a8954354a1a251a94153a851a850a89184918384a1a081
private theorem box17503_15_gram2120_checked : box17503_15_gram2120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2119_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2120_run (by decide +kernel)

private def box17503_15_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2119_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a853a851a850a89184918384a1a381a081))).map Grid.toRows)
private def box17503_15_gram2121_run0 : Option (Grid 11) := box17503_15_gram2121_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2121_run0_eq : (box17503_15_gram2119_right.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a853a851a850a89184918384a1a381a081)) = box17503_15_gram2121_run0 := by decide +kernel

private def box17503_15_gram2121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2121_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a8))).map Grid.toRows)
private def box17503_15_gram2121_run8 : Option (Grid 11) := box17503_15_gram2121_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2121_run8_eq : (box17503_15_gram2121_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a8)) = box17503_15_gram2121_run8 := by decide +kernel

private def box17503_15_gram2121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2121_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1))).map Grid.toRows)
private def box17503_15_gram2121_run16 : Option (Grid 11) := box17503_15_gram2121_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2121_run16_eq : (box17503_15_gram2121_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a04195a84098905292a1)) = box17503_15_gram2121_run16 := by decide +kernel

private def box17503_15_gram2121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2121_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_15_gram2121_run24 : Option (Grid 11) := box17503_15_gram2121_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2121_run24_eq : (box17503_15_gram2121_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_15_gram2121_run24 := by decide +kernel

private theorem box17503_15_gram2121_run : box17503_15_gram2119_right.bind (run row17503Orientation.signs 26 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a853a851a850a89184918384a1a381a081) = box17503_15_gram2121_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a853a851a850a89184918384a1a381a081 box17503_15_gram2121_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a8 box17503_15_gram2121_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094905250a140a1a04195a84098905292a1 box17503_15_gram2121_run16_eq (box17503_15_gram2121_run24_eq)))

def box17503_15_gram2121 : Tree 11 := .close 26 0x40988094905250a140a1a04195a84098905292a1a94195a89183954354a1a251a94193a853a851a850a89184918384a1a381a081
private theorem box17503_15_gram2121_checked : box17503_15_gram2121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2119_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2121_run (by decide +kernel)

def box17503_15_gram2119 : Tree 11 := .split 12 0x93a8a941918393a8a941918393a84381a941918484a1a381 8 10 (-35333929003348) box17503_15_gram2120 box17503_15_gram2121
private theorem box17503_15_gram2119_checked : box17503_15_gram2119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2113_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2119_run box17503_15_gram2119_left_eq box17503_15_gram2119_right_eq box17503_15_gram2120_checked box17503_15_gram2121_checked

def box17503_15_gram2113 : Tree 11 := .split 5 0x9381904191a840a18031 1 10 (121284412105608) box17503_15_gram2114 box17503_15_gram2119
private theorem box17503_15_gram2113_checked : box17503_15_gram2113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2105_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2113_run box17503_15_gram2113_left_eq box17503_15_gram2113_right_eq box17503_15_gram2114_checked box17503_15_gram2119_checked

def box17503_15_gram2105 : Tree 11 := .split 0 0x0 1 8 (189161105121101) box17503_15_gram2106 box17503_15_gram2113
private theorem box17503_15_gram2105_checked : box17503_15_gram2105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2089_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2105_run box17503_15_gram2105_left_eq box17503_15_gram2105_right_eq box17503_15_gram2106_checked box17503_15_gram2113_checked

def box17503_15_gram2089 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram2090 box17503_15_gram2105
theorem box17503_15_gram2089_checked : box17503_15_gram2089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2057_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2089_run box17503_15_gram2089_left_eq box17503_15_gram2089_right_eq box17503_15_gram2090_checked box17503_15_gram2105_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
