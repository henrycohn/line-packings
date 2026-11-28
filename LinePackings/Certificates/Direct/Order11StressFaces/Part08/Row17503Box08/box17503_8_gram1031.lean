module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1031_run : box17503_8_gram979_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram979_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram979_right

private def box17503_8_gram1031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1031_left : Option (Grid 11) := box17503_8_gram1031_leftRows.map Grid.ofRows
private theorem box17503_8_gram1031_left_eq : splitChild? row17503Orientation.signs box17503_8_gram979_right 0 0 1 8 (173611780115567) false = box17503_8_gram1031_left := by decide +kernel

private def box17503_8_gram1031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram979_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1031_right : Option (Grid 11) := box17503_8_gram1031_rightRows.map Grid.ofRows
private theorem box17503_8_gram1031_right_eq : splitChild? row17503Orientation.signs box17503_8_gram979_right 0 0 1 8 (173611780115567) true = box17503_8_gram1031_right := by decide +kernel

private def box17503_8_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1031_left.bind (run row17503Orientation.signs 4 0x9183a083a3818031))).map Grid.toRows)
private def box17503_8_gram1032_run0 : Option (Grid 11) := box17503_8_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1032_run0_eq : (box17503_8_gram1031_left.bind (run row17503Orientation.signs 4 0x9183a083a3818031)) = box17503_8_gram1032_run0 := by decide +kernel

private theorem box17503_8_gram1032_run : box17503_8_gram1031_left.bind (run row17503Orientation.signs 4 0x9183a083a3818031) = box17503_8_gram1032_run0 :=
  box17503_8_gram1032_run0_eq

private def box17503_8_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1032_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1032_left : Option (Grid 11) := box17503_8_gram1032_leftRows.map Grid.ofRows
private theorem box17503_8_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1032_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1032_left := by decide +kernel

private def box17503_8_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1032_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1032_right : Option (Grid 11) := box17503_8_gram1032_rightRows.map Grid.ofRows
private theorem box17503_8_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1032_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1032_right := by decide +kernel

private def box17503_8_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1032_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a575a154a1a25175a851a887a3a381a081))).map Grid.toRows)
private def box17503_8_gram1033_run0 : Option (Grid 11) := box17503_8_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1033_run0_eq : (box17503_8_gram1032_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a575a154a1a25175a851a887a3a381a081)) = box17503_8_gram1033_run0 := by decide +kernel

private def box17503_8_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1033_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a5))).map Grid.toRows)
private def box17503_8_gram1033_run8 : Option (Grid 11) := box17503_8_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1033_run8_eq : (box17503_8_gram1033_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a5)) = box17503_8_gram1033_run8 := by decide +kernel

private def box17503_8_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1033_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1033_run16 : Option (Grid 11) := box17503_8_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1033_run16_eq : (box17503_8_gram1033_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_8_gram1033_run16 := by decide +kernel

private def box17503_8_gram1033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1033_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_8_gram1033_run24 : Option (Grid 11) := box17503_8_gram1033_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1033_run24_eq : (box17503_8_gram1033_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_8_gram1033_run24 := by decide +kernel

private theorem box17503_8_gram1033_run : box17503_8_gram1032_left.bind (run row17503Orientation.signs 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a575a154a1a25175a851a887a3a381a081) = box17503_8_gram1033_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a575a154a1a25175a851a887a3a381a081 box17503_8_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a5 box17503_8_gram1033_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_8_gram1033_run16_eq (box17503_8_gram1033_run24_eq)))

private def box17503_8_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1033_run24 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1033_left : Option (Grid 11) := box17503_8_gram1033_leftRows.map Grid.ofRows
private theorem box17503_8_gram1033_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1033_run24 0 0 1 10 (109726581454583) false = box17503_8_gram1033_left := by decide +kernel

private def box17503_8_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1033_run24 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1033_right : Option (Grid 11) := box17503_8_gram1033_rightRows.map Grid.ofRows
private theorem box17503_8_gram1033_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1033_run24 0 0 1 10 (109726581454583) true = box17503_8_gram1033_right := by decide +kernel

private def box17503_8_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1033_left.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087a285918487a175a184a174a1a08182a0))).map Grid.toRows)
private def box17503_8_gram1034_run0 : Option (Grid 11) := box17503_8_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1034_run0_eq : (box17503_8_gram1033_left.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087a285918487a175a184a174a1a08182a0)) = box17503_8_gram1034_run0 := by decide +kernel

private def box17503_8_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1034_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087))).map Grid.toRows)
private def box17503_8_gram1034_run8 : Option (Grid 11) := box17503_8_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1034_run8_eq : (box17503_8_gram1034_run0.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087)) = box17503_8_gram1034_run8 := by decide +kernel

private def box17503_8_gram1034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1034_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1))).map Grid.toRows)
private def box17503_8_gram1034_run16 : Option (Grid 11) := box17503_8_gram1034_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1034_run16_eq : (box17503_8_gram1034_run8.bind (run row17503Orientation.signs 8 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1)) = box17503_8_gram1034_run16 := by decide +kernel

private def box17503_8_gram1034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1034_run16.bind (run row17503Orientation.signs 7 0x9142913292a142a19381a92121a0))).map Grid.toRows)
private def box17503_8_gram1034_run24 : Option (Grid 11) := box17503_8_gram1034_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1034_run24_eq : (box17503_8_gram1034_run16.bind (run row17503Orientation.signs 7 0x9142913292a142a19381a92121a0)) = box17503_8_gram1034_run24 := by decide +kernel

private theorem box17503_8_gram1034_run : box17503_8_gram1033_left.bind (run row17503Orientation.signs 31 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087a285918487a175a184a174a1a08182a0) = box17503_8_gram1034_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087a285918487a175a184a174a1a08182a0 box17503_8_gram1034_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087 box17503_8_gram1034_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1 box17503_8_gram1034_run16_eq (box17503_8_gram1034_run24_eq)))

def box17503_8_gram1034 : Tree 11 := .close 31 0x9142913292a142a19381a92121a0321021a942989276a285a974918392a1a98197819381725182a021a051a8a087a285918487a175a184a174a1a08182a0
private theorem box17503_8_gram1034_checked : box17503_8_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1033_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1034_run (by decide +kernel)

private def box17503_8_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1033_right.bind (run row17503Orientation.signs 8 0x72a1a285918375a154a19381904182a053a851a8918484a140a1a371))).map Grid.toRows)
private def box17503_8_gram1035_run0 : Option (Grid 11) := box17503_8_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1035_run0_eq : (box17503_8_gram1033_right.bind (run row17503Orientation.signs 8 0x72a1a285918375a154a19381904182a053a851a8918484a140a1a371)) = box17503_8_gram1035_run0 := by decide +kernel

private def box17503_8_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1035_run0.bind (run row17503Orientation.signs 6 0x72a1a285918375a154a19381))).map Grid.toRows)
private def box17503_8_gram1035_run8 : Option (Grid 11) := box17503_8_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1035_run8_eq : (box17503_8_gram1035_run0.bind (run row17503Orientation.signs 6 0x72a1a285918375a154a19381)) = box17503_8_gram1035_run8 := by decide +kernel

private theorem box17503_8_gram1035_run : box17503_8_gram1033_right.bind (run row17503Orientation.signs 14 0x72a1a285918375a154a19381904182a053a851a8918484a140a1a371) = box17503_8_gram1035_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x72a1a285918375a154a19381904182a053a851a8918484a140a1a371 box17503_8_gram1035_run0_eq (box17503_8_gram1035_run8_eq)

private def box17503_8_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1035_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1035_left : Option (Grid 11) := box17503_8_gram1035_leftRows.map Grid.ofRows
private theorem box17503_8_gram1035_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1035_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1035_left := by decide +kernel

private def box17503_8_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1035_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1035_right : Option (Grid 11) := box17503_8_gram1035_rightRows.map Grid.ofRows
private theorem box17503_8_gram1035_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1035_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1035_right := by decide +kernel

private def box17503_8_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1035_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a892769184954384a197814381a0818031))).map Grid.toRows)
private def box17503_8_gram1036_run0 : Option (Grid 11) := box17503_8_gram1036_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1036_run0_eq : (box17503_8_gram1035_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a892769184954384a197814381a0818031)) = box17503_8_gram1036_run0 := by decide +kernel

private def box17503_8_gram1036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1036_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a050a8))).map Grid.toRows)
private def box17503_8_gram1036_run8 : Option (Grid 11) := box17503_8_gram1036_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1036_run8_eq : (box17503_8_gram1036_run0.bind (run row17503Orientation.signs 7 0x8094905292a1a981408121a050a8)) = box17503_8_gram1036_run8 := by decide +kernel

private theorem box17503_8_gram1036_run : box17503_8_gram1035_left.bind (run row17503Orientation.signs 15 0x8094905292a1a981408121a050a892769184954384a197814381a0818031) = box17503_8_gram1036_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a981408121a050a892769184954384a197814381a0818031 box17503_8_gram1036_run0_eq (box17503_8_gram1036_run8_eq)

def box17503_8_gram1036 : Tree 11 := .close 15 0x8094905292a1a981408121a050a892769184954384a197814381a0818031
private theorem box17503_8_gram1036_checked : box17503_8_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1035_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1036_run (by decide +kernel)

private def box17503_8_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1035_right.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a891849183954384a193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1037_run0 : Option (Grid 11) := box17503_8_gram1037_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1037_run0_eq : (box17503_8_gram1035_right.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a891849183954384a193814381a0818031)) = box17503_8_gram1037_run0 := by decide +kernel

private def box17503_8_gram1037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1037_run0.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a8))).map Grid.toRows)
private def box17503_8_gram1037_run8 : Option (Grid 11) := box17503_8_gram1037_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1037_run8_eq : (box17503_8_gram1037_run0.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a8)) = box17503_8_gram1037_run8 := by decide +kernel

private def box17503_8_gram1037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1037_run8.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781))).map Grid.toRows)
private def box17503_8_gram1037_run16 : Option (Grid 11) := box17503_8_gram1037_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1037_run16_eq : (box17503_8_gram1037_run8.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781)) = box17503_8_gram1037_run16 := by decide +kernel

private def box17503_8_gram1037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1037_run16.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285))).map Grid.toRows)
private def box17503_8_gram1037_run24 : Option (Grid 11) := box17503_8_gram1037_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1037_run24_eq : (box17503_8_gram1037_run16.bind (run row17503Orientation.signs 8 0xa92191a0a940a920409821a772969276a2859285)) = box17503_8_gram1037_run24 := by decide +kernel

private def box17503_8_gram1037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1037_run24.bind (run row17503Orientation.signs 2 0xa92191a0))).map Grid.toRows)
private def box17503_8_gram1037_run32 : Option (Grid 11) := box17503_8_gram1037_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1037_run32_eq : (box17503_8_gram1037_run24.bind (run row17503Orientation.signs 2 0xa92191a0)) = box17503_8_gram1037_run32 := by decide +kernel

private theorem box17503_8_gram1037_run : box17503_8_gram1035_right.bind (run row17503Orientation.signs 34 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a891849183954384a193814381a0818031) = box17503_8_gram1037_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a891849183954384a193814381a0818031 box17503_8_gram1037_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a8 box17503_8_gram1037_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781 box17503_8_gram1037_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191a0a940a920409821a772969276a2859285 box17503_8_gram1037_run24_eq (box17503_8_gram1037_run32_eq))))

def box17503_8_gram1037 : Tree 11 := .close 34 0xa92191a0a940a920409821a772969276a2859285908495439762905254a192a1a9819781938143814081725182a021a051a850a891849183954384a193814381a0818031
private theorem box17503_8_gram1037_checked : box17503_8_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1035_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1037_run (by decide +kernel)

def box17503_8_gram1035 : Tree 11 := .split 14 0x72a1a285918375a154a19381904182a053a851a8918484a140a1a371 1 8 (161374410411196) box17503_8_gram1036 box17503_8_gram1037
private theorem box17503_8_gram1035_checked : box17503_8_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1033_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1035_run box17503_8_gram1035_left_eq box17503_8_gram1035_right_eq box17503_8_gram1036_checked box17503_8_gram1037_checked

def box17503_8_gram1033 : Tree 11 := .split 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a08787a17451425187a575a154a1a25175a851a887a3a381a081 1 10 (109726581454583) box17503_8_gram1034 box17503_8_gram1035
private theorem box17503_8_gram1033_checked : box17503_8_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1032_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1033_run box17503_8_gram1033_left_eq box17503_8_gram1033_right_eq box17503_8_gram1034_checked box17503_8_gram1035_checked

private def box17503_8_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1032_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a154a1a25175a851a8918487a384a1a081))).map Grid.toRows)
private def box17503_8_gram1038_run0 : Option (Grid 11) := box17503_8_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1038_run0_eq : (box17503_8_gram1032_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a154a1a25175a851a8918487a384a1a081)) = box17503_8_gram1038_run0 := by decide +kernel

private def box17503_8_gram1038_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1038_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a1))).map Grid.toRows)
private def box17503_8_gram1038_run8 : Option (Grid 11) := box17503_8_gram1038_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1038_run8_eq : (box17503_8_gram1038_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a1)) = box17503_8_gram1038_run8 := by decide +kernel

private def box17503_8_gram1038_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1038_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087))).map Grid.toRows)
private def box17503_8_gram1038_run16 : Option (Grid 11) := box17503_8_gram1038_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1038_run16_eq : (box17503_8_gram1038_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285978182a075a8a087)) = box17503_8_gram1038_run16 := by decide +kernel

private def box17503_8_gram1038_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1038_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_8_gram1038_run24 : Option (Grid 11) := box17503_8_gram1038_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1038_run24_eq : (box17503_8_gram1038_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_8_gram1038_run24 := by decide +kernel

private theorem box17503_8_gram1038_run : box17503_8_gram1032_right.bind (run row17503Orientation.signs 25 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a154a1a25175a851a8918487a384a1a081) = box17503_8_gram1038_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a154a1a25175a851a8918487a384a1a081 box17503_8_gram1038_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a1 box17503_8_gram1038_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a285978182a075a8a087 box17503_8_gram1038_run16_eq (box17503_8_gram1038_run24_eq)))

private def box17503_8_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1038_run24 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1038_left : Option (Grid 11) := box17503_8_gram1038_leftRows.map Grid.ofRows
private theorem box17503_8_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1038_run24 0 0 1 10 (109726581454583) false = box17503_8_gram1038_left := by decide +kernel

private def box17503_8_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1038_run24 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1038_right : Option (Grid 11) := box17503_8_gram1038_rightRows.map Grid.ofRows
private theorem box17503_8_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1038_run24 0 0 1 10 (109726581454583) true = box17503_8_gram1038_right := by decide +kernel

private def box17503_8_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1038_left.bind (run row17503Orientation.signs 8 0xa094905295a192a140a1a9819031a92121a050a8a0879276a2857285918487a175a184a1a08182a0))).map Grid.toRows)
private def box17503_8_gram1039_run0 : Option (Grid 11) := box17503_8_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1039_run0_eq : (box17503_8_gram1038_left.bind (run row17503Orientation.signs 8 0xa094905295a192a140a1a9819031a92121a050a8a0879276a2857285918487a175a184a1a08182a0)) = box17503_8_gram1039_run0 := by decide +kernel

private def box17503_8_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1039_run0.bind (run row17503Orientation.signs 8 0xa094905295a192a140a1a9819031a92121a050a8a0879276))).map Grid.toRows)
private def box17503_8_gram1039_run8 : Option (Grid 11) := box17503_8_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1039_run8_eq : (box17503_8_gram1039_run0.bind (run row17503Orientation.signs 8 0xa094905295a192a140a1a9819031a92121a050a8a0879276)) = box17503_8_gram1039_run8 := by decide +kernel

private def box17503_8_gram1039_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1039_run8.bind (run row17503Orientation.signs 4 0xa094905295a192a1))).map Grid.toRows)
private def box17503_8_gram1039_run16 : Option (Grid 11) := box17503_8_gram1039_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1039_run16_eq : (box17503_8_gram1039_run8.bind (run row17503Orientation.signs 4 0xa094905295a192a1)) = box17503_8_gram1039_run16 := by decide +kernel

private theorem box17503_8_gram1039_run : box17503_8_gram1038_left.bind (run row17503Orientation.signs 20 0xa094905295a192a140a1a9819031a92121a050a8a0879276a2857285918487a175a184a1a08182a0) = box17503_8_gram1039_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa094905295a192a140a1a9819031a92121a050a8a0879276a2857285918487a175a184a1a08182a0 box17503_8_gram1039_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa094905295a192a140a1a9819031a92121a050a8a0879276 box17503_8_gram1039_run8_eq (box17503_8_gram1039_run16_eq))

def box17503_8_gram1039 : Tree 11 := .close 20 0xa094905295a192a140a1a9819031a92121a050a8a0879276a2857285918487a175a184a1a08182a0
private theorem box17503_8_gram1039_checked : box17503_8_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1038_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1039_run (by decide +kernel)

private def box17503_8_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1038_right.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a053a851a8a285918484a174a1a37182a0))).map Grid.toRows)
private def box17503_8_gram1040_run0 : Option (Grid 11) := box17503_8_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1040_run0_eq : (box17503_8_gram1038_right.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a053a851a8a285918484a174a1a37182a0)) = box17503_8_gram1040_run0 := by decide +kernel

private def box17503_8_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_run0.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a0))).map Grid.toRows)
private def box17503_8_gram1040_run8 : Option (Grid 11) := box17503_8_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1040_run8_eq : (box17503_8_gram1040_run0.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a0)) = box17503_8_gram1040_run8 := by decide +kernel

private def box17503_8_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_run8.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0))).map Grid.toRows)
private def box17503_8_gram1040_run16 : Option (Grid 11) := box17503_8_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1040_run16_eq : (box17503_8_gram1040_run8.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0)) = box17503_8_gram1040_run16 := by decide +kernel

private def box17503_8_gram1040_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_run16.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a941))).map Grid.toRows)
private def box17503_8_gram1040_run24 : Option (Grid 11) := box17503_8_gram1040_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1040_run24_eq : (box17503_8_gram1040_run16.bind (run row17503Orientation.signs 8 0x4298927692a19781a285918342a193817251a941)) = box17503_8_gram1040_run24 := by decide +kernel

private def box17503_8_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_run24.bind (run row17503Orientation.signs 2 0x42989276))).map Grid.toRows)
private def box17503_8_gram1040_run32 : Option (Grid 11) := box17503_8_gram1040_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1040_run32_eq : (box17503_8_gram1040_run24.bind (run row17503Orientation.signs 2 0x42989276)) = box17503_8_gram1040_run32 := by decide +kernel

private theorem box17503_8_gram1040_run : box17503_8_gram1038_right.bind (run row17503Orientation.signs 34 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a053a851a8a285918484a174a1a37182a0) = box17503_8_gram1040_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a053a851a8a285918484a174a1a37182a0 box17503_8_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a0 box17503_8_gram1040_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0 box17503_8_gram1040_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4298927692a19781a285918342a193817251a941 box17503_8_gram1040_run24_eq (box17503_8_gram1040_run32_eq))))

private def box17503_8_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1040_run32 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1040_left : Option (Grid 11) := box17503_8_gram1040_leftRows.map Grid.ofRows
private theorem box17503_8_gram1040_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1040_run32 0 0 1 8 (161374410411196) false = box17503_8_gram1040_left := by decide +kernel

private def box17503_8_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1040_run32 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1040_right : Option (Grid 11) := box17503_8_gram1040_rightRows.map Grid.ofRows
private theorem box17503_8_gram1040_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1040_run32 0 0 1 8 (161374410411196) true = box17503_8_gram1040_right := by decide +kernel

private def box17503_8_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276928582949543924387a184a192a1a981978193814381))).map Grid.toRows)
private def box17503_8_gram1041_run0 : Option (Grid 11) := box17503_8_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1041_run0_eq : (box17503_8_gram1040_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276928582949543924387a184a192a1a981978193814381)) = box17503_8_gram1041_run0 := by decide +kernel

private def box17503_8_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1041_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276928582949543))).map Grid.toRows)
private def box17503_8_gram1041_run8 : Option (Grid 11) := box17503_8_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1041_run8_eq : (box17503_8_gram1041_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276928582949543)) = box17503_8_gram1041_run8 := by decide +kernel

private theorem box17503_8_gram1041_run : box17503_8_gram1040_left.bind (run row17503Orientation.signs 16 0x429882a742a772969276928582949543924387a184a192a1a981978193814381) = box17503_8_gram1041_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x429882a742a772969276928582949543924387a184a192a1a981978193814381 box17503_8_gram1041_run0_eq (box17503_8_gram1041_run8_eq)

def box17503_8_gram1041 : Tree 11 := .close 16 0x429882a742a772969276928582949543924387a184a192a1a981978193814381
private theorem box17503_8_gram1041_checked : box17503_8_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1040_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1041_run (by decide +kernel)

private def box17503_8_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1040_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4829495439243a98284a192a1a98193814381))).map Grid.toRows)
private def box17503_8_gram1042_run0 : Option (Grid 11) := box17503_8_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1042_run0_eq : (box17503_8_gram1040_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4829495439243a98284a192a1a98193814381)) = box17503_8_gram1042_run0 := by decide +kernel

private def box17503_8_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1042_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a48294))).map Grid.toRows)
private def box17503_8_gram1042_run8 : Option (Grid 11) := box17503_8_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1042_run8_eq : (box17503_8_gram1042_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a48294)) = box17503_8_gram1042_run8 := by decide +kernel

private def box17503_8_gram1042_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1042_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram1042_run16 : Option (Grid 11) := box17503_8_gram1042_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1042_run16_eq : (box17503_8_gram1042_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram1042_run16 := by decide +kernel

private theorem box17503_8_gram1042_run : box17503_8_gram1040_right.bind (run row17503Orientation.signs 17 0x21a7219772969276a285928597a491a4829495439243a98284a192a1a98193814381) = box17503_8_gram1042_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285928597a491a4829495439243a98284a192a1a98193814381 box17503_8_gram1042_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285928597a491a48294 box17503_8_gram1042_run8_eq (box17503_8_gram1042_run16_eq))

def box17503_8_gram1042 : Tree 11 := .close 17 0x21a7219772969276a285928597a491a4829495439243a98284a192a1a98193814381
private theorem box17503_8_gram1042_checked : box17503_8_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1040_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1042_run (by decide +kernel)

def box17503_8_gram1040 : Tree 11 := .split 34 0x4298927692a19781a285918342a193817251a94182a021a03210a2859183938182a021a0a2859183938182a0a28575a154a182a053a851a8a285918484a174a1a37182a0 1 8 (161374410411196) box17503_8_gram1041 box17503_8_gram1042
private theorem box17503_8_gram1040_checked : box17503_8_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1038_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1040_run box17503_8_gram1040_left_eq box17503_8_gram1040_right_eq box17503_8_gram1041_checked box17503_8_gram1042_checked

def box17503_8_gram1038 : Tree 11 := .split 25 0xa28582a0a28582a0a285978182a075a8a087918387a193817451425170a887a575a154a1a25175a851a8918487a384a1a081 1 10 (109726581454583) box17503_8_gram1039 box17503_8_gram1040
private theorem box17503_8_gram1038_checked : box17503_8_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1032_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1038_run box17503_8_gram1038_left_eq box17503_8_gram1038_right_eq box17503_8_gram1039_checked box17503_8_gram1040_checked

def box17503_8_gram1032 : Tree 11 := .split 4 0x9183a083a3818031 8 10 (-59235188271883) box17503_8_gram1033 box17503_8_gram1038
private theorem box17503_8_gram1032_checked : box17503_8_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1031_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1032_run box17503_8_gram1032_left_eq box17503_8_gram1032_right_eq box17503_8_gram1033_checked box17503_8_gram1038_checked

private def box17503_8_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1031_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031))).map Grid.toRows)
private def box17503_8_gram1043_run0 : Option (Grid 11) := box17503_8_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1043_run0_eq : (box17503_8_gram1031_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031)) = box17503_8_gram1043_run0 := by decide +kernel

private theorem box17503_8_gram1043_run : box17503_8_gram1031_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031) = box17503_8_gram1043_run0 :=
  box17503_8_gram1043_run0_eq

private def box17503_8_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1043_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1043_left : Option (Grid 11) := box17503_8_gram1043_leftRows.map Grid.ofRows
private theorem box17503_8_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1043_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1043_left := by decide +kernel

private def box17503_8_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1043_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1043_right : Option (Grid 11) := box17503_8_gram1043_rightRows.map Grid.ofRows
private theorem box17503_8_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1043_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1043_right := by decide +kernel

private theorem box17503_8_gram1044_run : box17503_8_gram1043_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1043_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1043_left

private def box17503_8_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1043_left 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1044_left : Option (Grid 11) := box17503_8_gram1044_leftRows.map Grid.ofRows
private theorem box17503_8_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1043_left 0 0 1 10 (109726581454583) false = box17503_8_gram1044_left := by decide +kernel

private def box17503_8_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1043_left 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1044_right : Option (Grid 11) := box17503_8_gram1044_rightRows.map Grid.ofRows
private theorem box17503_8_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1043_left 0 0 1 10 (109726581454583) true = box17503_8_gram1044_right := by decide +kernel

private def box17503_8_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1044_left.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8a083a381))).map Grid.toRows)
private def box17503_8_gram1045_run0 : Option (Grid 11) := box17503_8_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1045_run0_eq : (box17503_8_gram1044_left.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8a083a381)) = box17503_8_gram1045_run0 := by decide +kernel

private theorem box17503_8_gram1045_run : box17503_8_gram1044_left.bind (run row17503Orientation.signs 6 0x87a575a1a25151a8a083a381) = box17503_8_gram1045_run0 :=
  box17503_8_gram1045_run0_eq

private def box17503_8_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1045_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1045_left : Option (Grid 11) := box17503_8_gram1045_leftRows.map Grid.ofRows
private theorem box17503_8_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1045_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1045_left := by decide +kernel

private def box17503_8_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1045_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1045_right : Option (Grid 11) := box17503_8_gram1045_rightRows.map Grid.ofRows
private theorem box17503_8_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1045_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1045_right := by decide +kernel

private def box17503_8_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1045_left.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1046_run0 : Option (Grid 11) := box17503_8_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1046_run0_eq : (box17503_8_gram1045_left.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a89184918387a184a1a3819381a0818031)) = box17503_8_gram1046_run0 := by decide +kernel

private def box17503_8_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1046_run0.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a8))).map Grid.toRows)
private def box17503_8_gram1046_run8 : Option (Grid 11) := box17503_8_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1046_run8_eq : (box17503_8_gram1046_run0.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a8)) = box17503_8_gram1046_run8 := by decide +kernel

private def box17503_8_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1046_run8.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183))).map Grid.toRows)
private def box17503_8_gram1046_run16 : Option (Grid 11) := box17503_8_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1046_run16_eq : (box17503_8_gram1046_run8.bind (run row17503Orientation.signs 8 0x9762972121a072969276a28592859781725182a021a0a2859183)) = box17503_8_gram1046_run16 := by decide +kernel

private def box17503_8_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1046_run16.bind (run row17503Orientation.signs 5 0x9762972121a072969276))).map Grid.toRows)
private def box17503_8_gram1046_run24 : Option (Grid 11) := box17503_8_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1046_run24_eq : (box17503_8_gram1046_run16.bind (run row17503Orientation.signs 5 0x9762972121a072969276)) = box17503_8_gram1046_run24 := by decide +kernel

private theorem box17503_8_gram1046_run : box17503_8_gram1045_left.bind (run row17503Orientation.signs 29 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a89184918387a184a1a3819381a0818031) = box17503_8_gram1046_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a89184918387a184a1a3819381a0818031 box17503_8_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a8 box17503_8_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9762972121a072969276a28592859781725182a021a0a2859183 box17503_8_gram1046_run16_eq (box17503_8_gram1046_run24_eq)))

def box17503_8_gram1046 : Tree 11 := .close 29 0x9762972121a072969276a28592859781725182a021a0a2859183954375a154a19381438182a053a851a89184918387a184a1a3819381a0818031
private theorem box17503_8_gram1046_checked : box17503_8_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1045_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1046_run (by decide +kernel)

private def box17503_8_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1045_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram1047_run0 : Option (Grid 11) := box17503_8_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1047_run0_eq : (box17503_8_gram1045_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031)) = box17503_8_gram1047_run0 := by decide +kernel

private def box17503_8_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1047_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1047_run8 : Option (Grid 11) := box17503_8_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1047_run8_eq : (box17503_8_gram1047_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_8_gram1047_run8 := by decide +kernel

private theorem box17503_8_gram1047_run : box17503_8_gram1045_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031) = box17503_8_gram1047_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031 box17503_8_gram1047_run0_eq (box17503_8_gram1047_run8_eq)

private def box17503_8_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1047_run8 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram1047_left : Option (Grid 11) := box17503_8_gram1047_leftRows.map Grid.ofRows
private theorem box17503_8_gram1047_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1047_run8 0 0 1 10 (103415157306745) false = box17503_8_gram1047_left := by decide +kernel

private def box17503_8_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1047_run8 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram1047_right : Option (Grid 11) := box17503_8_gram1047_rightRows.map Grid.ofRows
private theorem box17503_8_gram1047_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1047_run8 0 0 1 10 (103415157306745) true = box17503_8_gram1047_right := by decide +kernel

private def box17503_8_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1047_left.bind (run row17503Orientation.signs 8 0x21a921a772969276918497a184a192a17251a94121a0))).map Grid.toRows)
private def box17503_8_gram1048_run0 : Option (Grid 11) := box17503_8_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1048_run0_eq : (box17503_8_gram1047_left.bind (run row17503Orientation.signs 8 0x21a921a772969276918497a184a192a17251a94121a0)) = box17503_8_gram1048_run0 := by decide +kernel

private def box17503_8_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1048_run0.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_8_gram1048_run8 : Option (Grid 11) := box17503_8_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1048_run8_eq : (box17503_8_gram1048_run0.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_8_gram1048_run8 := by decide +kernel

private theorem box17503_8_gram1048_run : box17503_8_gram1047_left.bind (run row17503Orientation.signs 11 0x21a921a772969276918497a184a192a17251a94121a0) = box17503_8_gram1048_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276918497a184a192a17251a94121a0 box17503_8_gram1048_run0_eq (box17503_8_gram1048_run8_eq)

def box17503_8_gram1048 : Tree 11 := .close 11 0x21a921a772969276918497a184a192a17251a94121a0
private theorem box17503_8_gram1048_checked : box17503_8_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1047_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1048_run (by decide +kernel)

private def box17503_8_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1047_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a0918484a1))).map Grid.toRows)
private def box17503_8_gram1049_run0 : Option (Grid 11) := box17503_8_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1049_run0_eq : (box17503_8_gram1047_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a0918484a1)) = box17503_8_gram1049_run0 := by decide +kernel

private theorem box17503_8_gram1049_run : box17503_8_gram1047_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a0918484a1) = box17503_8_gram1049_run0 :=
  box17503_8_gram1049_run0_eq

def box17503_8_gram1049 : Tree 11 := .close 8 0x927697a192a17251a94121a0918484a1
private theorem box17503_8_gram1049_checked : box17503_8_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1047_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1049_run (by decide +kernel)

def box17503_8_gram1047 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a075a1a25191a851a8918484a1a0818031 1 10 (103415157306745) box17503_8_gram1048 box17503_8_gram1049
private theorem box17503_8_gram1047_checked : box17503_8_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1045_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1047_run box17503_8_gram1047_left_eq box17503_8_gram1047_right_eq box17503_8_gram1048_checked box17503_8_gram1049_checked

def box17503_8_gram1045 : Tree 11 := .split 6 0x87a575a1a25151a8a083a381 1 8 (185849149819938) box17503_8_gram1046 box17503_8_gram1047
private theorem box17503_8_gram1045_checked : box17503_8_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1045_run box17503_8_gram1045_left_eq box17503_8_gram1045_right_eq box17503_8_gram1046_checked box17503_8_gram1047_checked

private def box17503_8_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1044_right.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381))).map Grid.toRows)
private def box17503_8_gram1050_run0 : Option (Grid 11) := box17503_8_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1050_run0_eq : (box17503_8_gram1044_right.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381)) = box17503_8_gram1050_run0 := by decide +kernel

private theorem box17503_8_gram1050_run : box17503_8_gram1044_right.bind (run row17503Orientation.signs 5 0x9031938191a8a083a381) = box17503_8_gram1050_run0 :=
  box17503_8_gram1050_run0_eq

private def box17503_8_gram1050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1050_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1050_left : Option (Grid 11) := box17503_8_gram1050_leftRows.map Grid.ofRows
private theorem box17503_8_gram1050_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1050_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1050_left := by decide +kernel

private def box17503_8_gram1050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1050_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1050_right : Option (Grid 11) := box17503_8_gram1050_rightRows.map Grid.ofRows
private theorem box17503_8_gram1050_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1050_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1050_right := by decide +kernel

private def box17503_8_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1050_left.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1051_run0 : Option (Grid 11) := box17503_8_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run0_eq : (box17503_8_gram1050_left.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a850a8918484a140a1a3819381a0818031)) = box17503_8_gram1051_run0 := by decide +kernel

private def box17503_8_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run0.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a8))).map Grid.toRows)
private def box17503_8_gram1051_run8 : Option (Grid 11) := box17503_8_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run8_eq : (box17503_8_gram1051_run0.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a8)) = box17503_8_gram1051_run8 := by decide +kernel

private def box17503_8_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run8.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a0))).map Grid.toRows)
private def box17503_8_gram1051_run16 : Option (Grid 11) := box17503_8_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run16_eq : (box17503_8_gram1051_run8.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a0)) = box17503_8_gram1051_run16 := by decide +kernel

private def box17503_8_gram1051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run16.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a941))).map Grid.toRows)
private def box17503_8_gram1051_run24 : Option (Grid 11) := box17503_8_gram1051_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run24_eq : (box17503_8_gram1051_run16.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a941)) = box17503_8_gram1051_run24 := by decide +kernel

private def box17503_8_gram1051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run24.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490))).map Grid.toRows)
private def box17503_8_gram1051_run32 : Option (Grid 11) := box17503_8_gram1051_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run32_eq : (box17503_8_gram1051_run24.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490)) = box17503_8_gram1051_run32 := by decide +kernel

private def box17503_8_gram1051_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run32.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052))).map Grid.toRows)
private def box17503_8_gram1051_run40 : Option (Grid 11) := box17503_8_gram1051_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run40_eq : (box17503_8_gram1051_run32.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052)) = box17503_8_gram1051_run40 := by decide +kernel

private def box17503_8_gram1051_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1051_run40.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a17251))).map Grid.toRows)
private def box17503_8_gram1051_run48 : Option (Grid 11) := box17503_8_gram1051_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1051_run48_eq : (box17503_8_gram1051_run40.bind (run row17503Orientation.signs 8 0x2197729692769184976297a192a17251)) = box17503_8_gram1051_run48 := by decide +kernel

private theorem box17503_8_gram1051_run : box17503_8_gram1050_left.bind (run row17503Orientation.signs 56 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a850a8918484a140a1a3819381a0818031) = box17503_8_gram1051_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a850a8918484a140a1a3819381a0818031 box17503_8_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a8 box17503_8_gram1051_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a0 box17503_8_gram1051_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a941 box17503_8_gram1051_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490 box17503_8_gram1051_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052 box17503_8_gram1051_run40_eq (box17503_8_gram1051_run48_eq))))))

def box17503_8_gram1051 : Tree 11 := .close 56 0x2197729692769184976297a192a1725121a08490a980a9404098918490849052849050a89285954340a14381a0418490409872969052a285928595439381a94182a0a2859183938182a0a285918382a075a154a193814381a251903153a851a850a8918484a140a1a3819381a0818031
private theorem box17503_8_gram1051_checked : box17503_8_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1050_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1051_run (by decide +kernel)

private def box17503_8_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1050_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941215091a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1052_run0 : Option (Grid 11) := box17503_8_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1052_run0_eq : (box17503_8_gram1050_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941215091a851a850a884a1a381a0818031)) = box17503_8_gram1052_run0 := by decide +kernel

private def box17503_8_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1052_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941))).map Grid.toRows)
private def box17503_8_gram1052_run8 : Option (Grid 11) := box17503_8_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1052_run8_eq : (box17503_8_gram1052_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941)) = box17503_8_gram1052_run8 := by decide +kernel

private def box17503_8_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1052_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a251))).map Grid.toRows)
private def box17503_8_gram1052_run16 : Option (Grid 11) := box17503_8_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1052_run16_eq : (box17503_8_gram1052_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a943a25121a093a8a943a251)) = box17503_8_gram1052_run16 := by decide +kernel

private def box17503_8_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1052_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_8_gram1052_run24 : Option (Grid 11) := box17503_8_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1052_run24_eq : (box17503_8_gram1052_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_8_gram1052_run24 := by decide +kernel

private theorem box17503_8_gram1052_run : box17503_8_gram1050_right.bind (run row17503Orientation.signs 27 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941215091a851a850a884a1a381a0818031) = box17503_8_gram1052_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941215091a851a850a884a1a381a0818031 box17503_8_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941 box17503_8_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a093a8a943a25121a093a8a943a251 box17503_8_gram1052_run16_eq (box17503_8_gram1052_run24_eq)))

private def box17503_8_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1052_run24 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram1052_left : Option (Grid 11) := box17503_8_gram1052_leftRows.map Grid.ofRows
private theorem box17503_8_gram1052_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1052_run24 0 0 1 10 (116038005602420) false = box17503_8_gram1052_left := by decide +kernel

private def box17503_8_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1052_run24 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram1052_right : Option (Grid 11) := box17503_8_gram1052_rightRows.map Grid.ofRows
private theorem box17503_8_gram1052_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1052_run24 0 0 1 10 (116038005602420) true = box17503_8_gram1052_right := by decide +kernel

private def box17503_8_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1052_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram1053_run0 : Option (Grid 11) := box17503_8_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1053_run0_eq : (box17503_8_gram1052_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081a25121a0)) = box17503_8_gram1053_run0 := by decide +kernel

private def box17503_8_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1053_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a8))).map Grid.toRows)
private def box17503_8_gram1053_run8 : Option (Grid 11) := box17503_8_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1053_run8_eq : (box17503_8_gram1053_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a8)) = box17503_8_gram1053_run8 := by decide +kernel

private def box17503_8_gram1053_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1053_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a1))).map Grid.toRows)
private def box17503_8_gram1053_run16 : Option (Grid 11) := box17503_8_gram1053_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1053_run16_eq : (box17503_8_gram1053_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a2859285a943954397a1)) = box17503_8_gram1053_run16 := by decide +kernel

private def box17503_8_gram1053_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1053_run16.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_8_gram1053_run24 : Option (Grid 11) := box17503_8_gram1053_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1053_run24_eq : (box17503_8_gram1053_run16.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_8_gram1053_run24 := by decide +kernel

private theorem box17503_8_gram1053_run : box17503_8_gram1052_left.bind (run row17503Orientation.signs 28 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081a25121a0) = box17503_8_gram1053_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081a25121a0 box17503_8_gram1053_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a8 box17503_8_gram1053_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a29892768295a2859285a943954397a1 box17503_8_gram1053_run16_eq (box17503_8_gram1053_run24_eq)))

def box17503_8_gram1053 : Tree 11 := .close 28 0x312032a921a993a8a29892768295a2859285a943954397a154a14381725182a021a093a853a851a89184a94375a184a1a381a081a25121a0
private theorem box17503_8_gram1053_checked : box17503_8_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1052_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1053_run (by decide +kernel)

private def box17503_8_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1052_right.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_8_gram1054_run0 : Option (Grid 11) := box17503_8_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1054_run0_eq : (box17503_8_gram1052_right.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a487a3a94384a140a1a381a081a25121a0)) = box17503_8_gram1054_run0 := by decide +kernel

private def box17503_8_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1054_run0.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram1054_run8 : Option (Grid 11) := box17503_8_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1054_run8_eq : (box17503_8_gram1054_run0.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a4)) = box17503_8_gram1054_run8 := by decide +kernel

private def box17503_8_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1054_run8.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a1))).map Grid.toRows)
private def box17503_8_gram1054_run16 : Option (Grid 11) := box17503_8_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1054_run16_eq : (box17503_8_gram1054_run8.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a1)) = box17503_8_gram1054_run16 := by decide +kernel

private def box17503_8_gram1054_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1054_run16.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a251725142515021))).map Grid.toRows)
private def box17503_8_gram1054_run24 : Option (Grid 11) := box17503_8_gram1054_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1054_run24_eq : (box17503_8_gram1054_run16.bind (run row17503Orientation.signs 8 0x8094905250424298409892768295905292a1a251725142515021)) = box17503_8_gram1054_run24 := by decide +kernel

private def box17503_8_gram1054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1054_run24.bind (run row17503Orientation.signs 5 0x80949052504242984098))).map Grid.toRows)
private def box17503_8_gram1054_run32 : Option (Grid 11) := box17503_8_gram1054_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1054_run32_eq : (box17503_8_gram1054_run24.bind (run row17503Orientation.signs 5 0x80949052504242984098)) = box17503_8_gram1054_run32 := by decide +kernel

private theorem box17503_8_gram1054_run : box17503_8_gram1052_right.bind (run row17503Orientation.signs 37 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a487a3a94384a140a1a381a081a25121a0) = box17503_8_gram1054_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a487a3a94384a140a1a381a081a25121a0 box17503_8_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a4 box17503_8_gram1054_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a1 box17503_8_gram1054_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250424298409892768295905292a1a251725142515021 box17503_8_gram1054_run24_eq (box17503_8_gram1054_run32_eq))))

def box17503_8_gram1054 : Tree 11 := .close 37 0x8094905250424298409892768295905292a1a25172514251502121a097a895a8a943954387a175a154a14381a25182a021a093a851a850a891a487a3a94384a140a1a381a081a25121a0
private theorem box17503_8_gram1054_checked : box17503_8_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1052_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1054_run (by decide +kernel)

def box17503_8_gram1052 : Tree 11 := .split 27 0xa25121a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a893814381a251a941215091a851a850a884a1a381a0818031 1 10 (116038005602420) box17503_8_gram1053 box17503_8_gram1054
private theorem box17503_8_gram1052_checked : box17503_8_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1050_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1052_run box17503_8_gram1052_left_eq box17503_8_gram1052_right_eq box17503_8_gram1053_checked box17503_8_gram1054_checked

def box17503_8_gram1050 : Tree 11 := .split 5 0x9031938191a8a083a381 1 8 (185849149819938) box17503_8_gram1051 box17503_8_gram1052
private theorem box17503_8_gram1050_checked : box17503_8_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1044_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1050_run box17503_8_gram1050_left_eq box17503_8_gram1050_right_eq box17503_8_gram1051_checked box17503_8_gram1052_checked

def box17503_8_gram1044 : Tree 11 := .split 0 0x0 1 10 (109726581454583) box17503_8_gram1045 box17503_8_gram1050
private theorem box17503_8_gram1044_checked : box17503_8_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1043_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1044_run box17503_8_gram1044_left_eq box17503_8_gram1044_right_eq box17503_8_gram1045_checked box17503_8_gram1050_checked

private def box17503_8_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1043_right.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_8_gram1055_run0 : Option (Grid 11) := box17503_8_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1055_run0_eq : (box17503_8_gram1043_right.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_8_gram1055_run0 := by decide +kernel

private theorem box17503_8_gram1055_run : box17503_8_gram1043_right.bind (run row17503Orientation.signs 4 0x9183938191839381) = box17503_8_gram1055_run0 :=
  box17503_8_gram1055_run0_eq

private def box17503_8_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1055_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram1055_left : Option (Grid 11) := box17503_8_gram1055_leftRows.map Grid.ofRows
private theorem box17503_8_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1055_run0 0 0 1 10 (109726581454583) false = box17503_8_gram1055_left := by decide +kernel

private def box17503_8_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1055_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram1055_right : Option (Grid 11) := box17503_8_gram1055_rightRows.map Grid.ofRows
private theorem box17503_8_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1055_run0 0 0 1 10 (109726581454583) true = box17503_8_gram1055_right := by decide +kernel

private def box17503_8_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1055_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_8_gram1056_run0 : Option (Grid 11) := box17503_8_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1056_run0_eq : (box17503_8_gram1055_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_8_gram1056_run0 := by decide +kernel

private theorem box17503_8_gram1056_run : box17503_8_gram1055_left.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_8_gram1056_run0 :=
  box17503_8_gram1056_run0_eq

private def box17503_8_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1056_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1056_left : Option (Grid 11) := box17503_8_gram1056_leftRows.map Grid.ofRows
private theorem box17503_8_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1056_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1056_left := by decide +kernel

private def box17503_8_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1056_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1056_right : Option (Grid 11) := box17503_8_gram1056_rightRows.map Grid.ofRows
private theorem box17503_8_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1056_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1056_right := by decide +kernel

private def box17503_8_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1056_left.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_8_gram1057_run0 : Option (Grid 11) := box17503_8_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1057_run0_eq : (box17503_8_gram1056_left.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a08791849183708387a184a19381a0818031)) = box17503_8_gram1057_run0 := by decide +kernel

private def box17503_8_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1057_run0.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a087))).map Grid.toRows)
private def box17503_8_gram1057_run8 : Option (Grid 11) := box17503_8_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1057_run8_eq : (box17503_8_gram1057_run0.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a087)) = box17503_8_gram1057_run8 := by decide +kernel

private def box17503_8_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1057_run8.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381))).map Grid.toRows)
private def box17503_8_gram1057_run16 : Option (Grid 11) := box17503_8_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1057_run16_eq : (box17503_8_gram1057_run8.bind (run row17503Orientation.signs 8 0x94324251932121305120321021a94296927697a154a192a1978193814381)) = box17503_8_gram1057_run16 := by decide +kernel

private def box17503_8_gram1057_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1057_run16.bind (run row17503Orientation.signs 7 0x94324251932121305120321021a9))).map Grid.toRows)
private def box17503_8_gram1057_run24 : Option (Grid 11) := box17503_8_gram1057_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1057_run24_eq : (box17503_8_gram1057_run16.bind (run row17503Orientation.signs 7 0x94324251932121305120321021a9)) = box17503_8_gram1057_run24 := by decide +kernel

private theorem box17503_8_gram1057_run : box17503_8_gram1056_left.bind (run row17503Orientation.signs 31 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a08791849183708387a184a19381a0818031) = box17503_8_gram1057_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a08791849183708387a184a19381a0818031 box17503_8_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a087 box17503_8_gram1057_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x94324251932121305120321021a94296927697a154a192a1978193814381 box17503_8_gram1057_run16_eq (box17503_8_gram1057_run24_eq)))

def box17503_8_gram1057 : Tree 11 := .close 31 0x94324251932121305120321021a94296927697a154a192a1978193814381a2517251a941215075a851a850a8a08791849183708387a184a19381a0818031
private theorem box17503_8_gram1057_checked : box17503_8_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1056_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1057_run (by decide +kernel)

private def box17503_8_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1056_right.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a051a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1058_run0 : Option (Grid 11) := box17503_8_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1058_run0_eq : (box17503_8_gram1056_right.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a051a89184918384a1a3819381a0818031)) = box17503_8_gram1058_run0 := by decide +kernel

private def box17503_8_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1058_run0.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a0))).map Grid.toRows)
private def box17503_8_gram1058_run8 : Option (Grid 11) := box17503_8_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1058_run8_eq : (box17503_8_gram1058_run0.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a0)) = box17503_8_gram1058_run8 := by decide +kernel

private def box17503_8_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1058_run8.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a941))).map Grid.toRows)
private def box17503_8_gram1058_run16 : Option (Grid 11) := box17503_8_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1058_run16_eq : (box17503_8_gram1058_run8.bind (run row17503Orientation.signs 8 0x4392934242a121a0321021a993a842989276a28597a192a172514251a941)) = box17503_8_gram1058_run16 := by decide +kernel

private def box17503_8_gram1058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1058_run16.bind (run row17503Orientation.signs 7 0x4392934242a121a0321021a993a8))).map Grid.toRows)
private def box17503_8_gram1058_run24 : Option (Grid 11) := box17503_8_gram1058_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1058_run24_eq : (box17503_8_gram1058_run16.bind (run row17503Orientation.signs 7 0x4392934242a121a0321021a993a8)) = box17503_8_gram1058_run24 := by decide +kernel

private theorem box17503_8_gram1058_run : box17503_8_gram1056_right.bind (run row17503Orientation.signs 31 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a051a89184918384a1a3819381a0818031) = box17503_8_gram1058_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a051a89184918384a1a3819381a0818031 box17503_8_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a0 box17503_8_gram1058_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4392934242a121a0321021a993a842989276a28597a192a172514251a941 box17503_8_gram1058_run16_eq (box17503_8_gram1058_run24_eq)))

def box17503_8_gram1058 : Tree 11 := .close 31 0x4392934242a121a0321021a993a842989276a28597a192a172514251a94182a021a0a285918354a19381438182a051a89184918384a1a3819381a0818031
private theorem box17503_8_gram1058_checked : box17503_8_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1058_run (by decide +kernel)

def box17503_8_gram1056 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (185849149819938) box17503_8_gram1057 box17503_8_gram1058
private theorem box17503_8_gram1056_checked : box17503_8_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1055_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1056_run box17503_8_gram1056_left_eq box17503_8_gram1056_right_eq box17503_8_gram1057_checked box17503_8_gram1058_checked

private theorem box17503_8_gram1059_run : box17503_8_gram1055_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1055_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1055_right

private def box17503_8_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1055_right 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1059_left : Option (Grid 11) := box17503_8_gram1059_leftRows.map Grid.ofRows
private theorem box17503_8_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1055_right 0 0 1 8 (185849149819938) false = box17503_8_gram1059_left := by decide +kernel

private def box17503_8_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1055_right 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1059_right : Option (Grid 11) := box17503_8_gram1059_rightRows.map Grid.ofRows
private theorem box17503_8_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1055_right 0 0 1 8 (185849149819938) true = box17503_8_gram1059_right := by decide +kernel

private def box17503_8_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1059_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a2519031215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1060_run0 : Option (Grid 11) := box17503_8_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1060_run0_eq : (box17503_8_gram1059_left.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a2519031215053a851a850a8918484a1a381a0818031)) = box17503_8_gram1060_run0 := by decide +kernel

private def box17503_8_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1060_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a25190312150))).map Grid.toRows)
private def box17503_8_gram1060_run8 : Option (Grid 11) := box17503_8_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1060_run8_eq : (box17503_8_gram1060_run0.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a25190312150)) = box17503_8_gram1060_run8 := by decide +kernel

private def box17503_8_gram1060_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1060_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_8_gram1060_run16 : Option (Grid 11) := box17503_8_gram1060_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1060_run16_eq : (box17503_8_gram1060_run8.bind (run row17503Orientation.signs 8 0x8410409890529285954382a093a8a285a94182a0)) = box17503_8_gram1060_run16 := by decide +kernel

private def box17503_8_gram1060_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1060_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_8_gram1060_run24 : Option (Grid 11) := box17503_8_gram1060_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1060_run24_eq : (box17503_8_gram1060_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_8_gram1060_run24 := by decide +kernel

private theorem box17503_8_gram1060_run : box17503_8_gram1059_left.bind (run row17503Orientation.signs 26 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a2519031215053a851a850a8918484a1a381a0818031) = box17503_8_gram1060_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a2519031215053a851a850a8918484a1a381a0818031 box17503_8_gram1060_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a25190312150 box17503_8_gram1060_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8410409890529285954382a093a8a285a94182a0 box17503_8_gram1060_run16_eq (box17503_8_gram1060_run24_eq)))

def box17503_8_gram1060 : Tree 11 := .close 26 0x8410409890529285954382a093a8a285a94182a0918354a1938143814081a2519031215053a851a850a8918484a1a381a0818031
private theorem box17503_8_gram1060_checked : box17503_8_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1059_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1060_run (by decide +kernel)

private def box17503_8_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1059_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1061_run0 : Option (Grid 11) := box17503_8_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run0_eq : (box17503_8_gram1059_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a850a890a4918484a140a1a381a0818031)) = box17503_8_gram1061_run0 := by decide +kernel

private def box17503_8_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram1061_run8 : Option (Grid 11) := box17503_8_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run8_eq : (box17503_8_gram1061_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a8)) = box17503_8_gram1061_run8 := by decide +kernel

private def box17503_8_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a1))).map Grid.toRows)
private def box17503_8_gram1061_run16 : Option (Grid 11) := box17503_8_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run16_eq : (box17503_8_gram1061_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a1)) = box17503_8_gram1061_run16 := by decide +kernel

private def box17503_8_gram1061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a941))).map Grid.toRows)
private def box17503_8_gram1061_run24 : Option (Grid 11) := box17503_8_gram1061_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run24_eq : (box17503_8_gram1061_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a941)) = box17503_8_gram1061_run24 := by decide +kernel

private def box17503_8_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285))).map Grid.toRows)
private def box17503_8_gram1061_run32 : Option (Grid 11) := box17503_8_gram1061_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run32_eq : (box17503_8_gram1061_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285)) = box17503_8_gram1061_run32 := by decide +kernel

private def box17503_8_gram1061_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a041))).map Grid.toRows)
private def box17503_8_gram1061_run40 : Option (Grid 11) := box17503_8_gram1061_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run40_eq : (box17503_8_gram1061_run32.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a041)) = box17503_8_gram1061_run40 := by decide +kernel

private def box17503_8_gram1061_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381))).map Grid.toRows)
private def box17503_8_gram1061_run48 : Option (Grid 11) := box17503_8_gram1061_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run48_eq : (box17503_8_gram1061_run40.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a2859184a94397a14381)) = box17503_8_gram1061_run48 := by decide +kernel

private def box17503_8_gram1061_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1061_run48.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_8_gram1061_run56 : Option (Grid 11) := box17503_8_gram1061_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1061_run56_eq : (box17503_8_gram1061_run48.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_8_gram1061_run56 := by decide +kernel

private theorem box17503_8_gram1061_run : box17503_8_gram1059_right.bind (run row17503Orientation.signs 59 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a850a890a4918484a140a1a381a0818031) = box17503_8_gram1061_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a850a890a4918484a140a1a381a0818031 box17503_8_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a8 box17503_8_gram1061_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a1 box17503_8_gram1061_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a941 box17503_8_gram1061_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285 box17503_8_gram1061_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a041 box17503_8_gram1061_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a2989276a2859184a94397a14381 box17503_8_gram1061_run48_eq (box17503_8_gram1061_run56_eq)))))))

def box17503_8_gram1061 : Tree 11 := .close 59 0x321032a921a993a8a2989276a2859184a94397a14381725182a021a08490a310918440a1a0418490409890439052928582a095a8a285a94182a0a285918382a093a8a285a94182a0a2859183954382a093a875a154a190a193814381a251a94153a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_8_gram1061_checked : box17503_8_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1059_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1061_run (by decide +kernel)

def box17503_8_gram1059 : Tree 11 := .split 0 0x0 1 8 (185849149819938) box17503_8_gram1060 box17503_8_gram1061
private theorem box17503_8_gram1059_checked : box17503_8_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1055_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1059_run box17503_8_gram1059_left_eq box17503_8_gram1059_right_eq box17503_8_gram1060_checked box17503_8_gram1061_checked

def box17503_8_gram1055 : Tree 11 := .split 4 0x9183938191839381 1 10 (109726581454583) box17503_8_gram1056 box17503_8_gram1059
private theorem box17503_8_gram1055_checked : box17503_8_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1043_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1055_run box17503_8_gram1055_left_eq box17503_8_gram1055_right_eq box17503_8_gram1056_checked box17503_8_gram1059_checked

def box17503_8_gram1043 : Tree 11 := .split 7 0x9183938191839381918384318031 8 10 (-59235188271883) box17503_8_gram1044 box17503_8_gram1055
private theorem box17503_8_gram1043_checked : box17503_8_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1031_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1043_run box17503_8_gram1043_left_eq box17503_8_gram1043_right_eq box17503_8_gram1044_checked box17503_8_gram1055_checked

def box17503_8_gram1031 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1032 box17503_8_gram1043
theorem box17503_8_gram1031_checked : box17503_8_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram979_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1031_run box17503_8_gram1031_left_eq box17503_8_gram1031_right_eq box17503_8_gram1032_checked box17503_8_gram1043_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
