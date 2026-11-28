module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram604_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_0_gram622_run0 : Option (Grid 11) := box17503_0_gram622_run0Rows.map Grid.ofRows
private theorem box17503_0_gram622_run0_eq : (box17503_0_gram604_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_0_gram622_run0 := by decide +kernel

private theorem box17503_0_gram622_run : box17503_0_gram604_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_0_gram622_run0 :=
  box17503_0_gram622_run0_eq

private def box17503_0_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram622_left : Option (Grid 11) := box17503_0_gram622_leftRows.map Grid.ofRows
private theorem box17503_0_gram622_left_eq : splitChild? row17503Orientation.signs box17503_0_gram622_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram622_left := by decide +kernel

private def box17503_0_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram622_right : Option (Grid 11) := box17503_0_gram622_rightRows.map Grid.ofRows
private theorem box17503_0_gram622_right_eq : splitChild? row17503Orientation.signs box17503_0_gram622_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram622_right := by decide +kernel

private theorem box17503_0_gram623_run : box17503_0_gram622_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram622_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram622_left

private def box17503_0_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_left 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram623_left : Option (Grid 11) := box17503_0_gram623_leftRows.map Grid.ofRows
private theorem box17503_0_gram623_left_eq : splitChild? row17503Orientation.signs box17503_0_gram622_left 0 0 1 8 (169508286910362) false = box17503_0_gram623_left := by decide +kernel

private def box17503_0_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_left 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram623_right : Option (Grid 11) := box17503_0_gram623_rightRows.map Grid.ofRows
private theorem box17503_0_gram623_right_eq : splitChild? row17503Orientation.signs box17503_0_gram622_left 0 0 1 8 (169508286910362) true = box17503_0_gram623_right := by decide +kernel

private def box17503_0_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram623_left.bind (run row17503Orientation.signs 4 0x9381918393818031))).map Grid.toRows)
private def box17503_0_gram624_run0 : Option (Grid 11) := box17503_0_gram624_run0Rows.map Grid.ofRows
private theorem box17503_0_gram624_run0_eq : (box17503_0_gram623_left.bind (run row17503Orientation.signs 4 0x9381918393818031)) = box17503_0_gram624_run0 := by decide +kernel

private theorem box17503_0_gram624_run : box17503_0_gram623_left.bind (run row17503Orientation.signs 4 0x9381918393818031) = box17503_0_gram624_run0 :=
  box17503_0_gram624_run0_eq

private def box17503_0_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram624_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram624_left : Option (Grid 11) := box17503_0_gram624_leftRows.map Grid.ofRows
private theorem box17503_0_gram624_left_eq : splitChild? row17503Orientation.signs box17503_0_gram624_run0 0 0 1 10 (129615691845372) false = box17503_0_gram624_left := by decide +kernel

private def box17503_0_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram624_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram624_right : Option (Grid 11) := box17503_0_gram624_rightRows.map Grid.ofRows
private theorem box17503_0_gram624_right_eq : splitChild? row17503Orientation.signs box17503_0_gram624_run0 0 0 1 10 (129615691845372) true = box17503_0_gram624_right := by decide +kernel

private def box17503_0_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram624_left.bind (run row17503Orientation.signs 7 0x54a14381a03151a884a1a381a371))).map Grid.toRows)
private def box17503_0_gram625_run0 : Option (Grid 11) := box17503_0_gram625_run0Rows.map Grid.ofRows
private theorem box17503_0_gram625_run0_eq : (box17503_0_gram624_left.bind (run row17503Orientation.signs 7 0x54a14381a03151a884a1a381a371)) = box17503_0_gram625_run0 := by decide +kernel

private theorem box17503_0_gram625_run : box17503_0_gram624_left.bind (run row17503Orientation.signs 7 0x54a14381a03151a884a1a381a371) = box17503_0_gram625_run0 :=
  box17503_0_gram625_run0_eq

private def box17503_0_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram625_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram625_left : Option (Grid 11) := box17503_0_gram625_leftRows.map Grid.ofRows
private theorem box17503_0_gram625_left_eq : splitChild? row17503Orientation.signs box17503_0_gram625_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram625_left := by decide +kernel

private def box17503_0_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram625_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram625_right : Option (Grid 11) := box17503_0_gram625_rightRows.map Grid.ofRows
private theorem box17503_0_gram625_right_eq : splitChild? row17503Orientation.signs box17503_0_gram625_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram625_right := by decide +kernel

private def box17503_0_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram625_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a14381a081a25153a851a8a08384a1a381))).map Grid.toRows)
private def box17503_0_gram626_run0 : Option (Grid 11) := box17503_0_gram626_run0Rows.map Grid.ofRows
private theorem box17503_0_gram626_run0_eq : (box17503_0_gram625_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a14381a081a25153a851a8a08384a1a381)) = box17503_0_gram626_run0 := by decide +kernel

private def box17503_0_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram626_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a1))).map Grid.toRows)
private def box17503_0_gram626_run8 : Option (Grid 11) := box17503_0_gram626_run8Rows.map Grid.ofRows
private theorem box17503_0_gram626_run8_eq : (box17503_0_gram626_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a1)) = box17503_0_gram626_run8 := by decide +kernel

private def box17503_0_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram626_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451))).map Grid.toRows)
private def box17503_0_gram626_run16 : Option (Grid 11) := box17503_0_gram626_run16Rows.map Grid.ofRows
private theorem box17503_0_gram626_run16_eq : (box17503_0_gram626_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a98190319276a28597a491a474a17451)) = box17503_0_gram626_run16 := by decide +kernel

private def box17503_0_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram626_run16.bind (run row17503Orientation.signs 3 0x8094905292a1))).map Grid.toRows)
private def box17503_0_gram626_run24 : Option (Grid 11) := box17503_0_gram626_run24Rows.map Grid.ofRows
private theorem box17503_0_gram626_run24_eq : (box17503_0_gram626_run16.bind (run row17503Orientation.signs 3 0x8094905292a1)) = box17503_0_gram626_run24 := by decide +kernel

private theorem box17503_0_gram626_run : box17503_0_gram625_left.bind (run row17503Orientation.signs 27 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a14381a081a25153a851a8a08384a1a381) = box17503_0_gram626_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a14381a081a25153a851a8a08384a1a381 box17503_0_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a1 box17503_0_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8094905292a1a98190319276a28597a491a474a17451 box17503_0_gram626_run16_eq (box17503_0_gram626_run24_eq)))

def box17503_0_gram626 : Tree 11 := .close 27 0x8094905292a1a98190319276a28597a491a474a17451725182a050a8a985954375a154a140a14381a081a25153a851a8a08384a1a381
private theorem box17503_0_gram626_checked : box17503_0_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram626_run (by decide +kernel)

private def box17503_0_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram625_right.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a25175a853a851a850a887a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram627_run0 : Option (Grid 11) := box17503_0_gram627_run0Rows.map Grid.ofRows
private theorem box17503_0_gram627_run0_eq : (box17503_0_gram625_right.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a25175a853a851a850a887a384a1a381a081)) = box17503_0_gram627_run0 := by decide +kernel

private def box17503_0_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram627_run0.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a251))).map Grid.toRows)
private def box17503_0_gram627_run8 : Option (Grid 11) := box17503_0_gram627_run8Rows.map Grid.ofRows
private theorem box17503_0_gram627_run8_eq : (box17503_0_gram627_run0.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a251)) = box17503_0_gram627_run8 := by decide +kernel

private def box17503_0_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram627_run8.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a0))).map Grid.toRows)
private def box17503_0_gram627_run16 : Option (Grid 11) := box17503_0_gram627_run16Rows.map Grid.ofRows
private theorem box17503_0_gram627_run16_eq : (box17503_0_gram627_run8.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a0)) = box17503_0_gram627_run16 := by decide +kernel

private def box17503_0_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram627_run16.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285))).map Grid.toRows)
private def box17503_0_gram627_run24 : Option (Grid 11) := box17503_0_gram627_run24Rows.map Grid.ofRows
private theorem box17503_0_gram627_run24_eq : (box17503_0_gram627_run16.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285)) = box17503_0_gram627_run24 := by decide +kernel

private def box17503_0_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram627_run24.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a2859285954390527251))).map Grid.toRows)
private def box17503_0_gram627_run32 : Option (Grid 11) := box17503_0_gram627_run32Rows.map Grid.ofRows
private theorem box17503_0_gram627_run32_eq : (box17503_0_gram627_run24.bind (run row17503Orientation.signs 8 0xa04240a1a0414298409882a772969276a2859285954390527251)) = box17503_0_gram627_run32 := by decide +kernel

private def box17503_0_gram627_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram627_run32.bind (run row17503Orientation.signs 5 0xa04240a1a04142984098))).map Grid.toRows)
private def box17503_0_gram627_run40 : Option (Grid 11) := box17503_0_gram627_run40Rows.map Grid.ofRows
private theorem box17503_0_gram627_run40_eq : (box17503_0_gram627_run32.bind (run row17503Orientation.signs 5 0xa04240a1a04142984098)) = box17503_0_gram627_run40 := by decide +kernel

private theorem box17503_0_gram627_run : box17503_0_gram625_right.bind (run row17503Orientation.signs 45 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a25175a853a851a850a887a384a1a381a081) = box17503_0_gram627_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a25175a853a851a850a887a384a1a381a081 box17503_0_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a251 box17503_0_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a0 box17503_0_gram627_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285 box17503_0_gram627_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa04240a1a0414298409882a772969276a2859285954390527251 box17503_0_gram627_run32_eq (box17503_0_gram627_run40_eq)))))

def box17503_0_gram627 : Tree 11 := .close 45 0xa04240a1a0414298409882a772969276a28592859543905272514251903182a021a053a89276a2859285954375a197819381a3717251873182a071a4918387a175a174a154a17451a25175a853a851a850a887a384a1a381a081
private theorem box17503_0_gram627_checked : box17503_0_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram627_run (by decide +kernel)

def box17503_0_gram625 : Tree 11 := .split 7 0x54a14381a03151a884a1a381a371 8 10 (-77590166124593) box17503_0_gram626 box17503_0_gram627
private theorem box17503_0_gram625_checked : box17503_0_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram625_run box17503_0_gram625_left_eq box17503_0_gram625_right_eq box17503_0_gram626_checked box17503_0_gram627_checked

private def box17503_0_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram624_right.bind (run row17503Orientation.signs 7 0x938191839381918391a451a4a371))).map Grid.toRows)
private def box17503_0_gram628_run0 : Option (Grid 11) := box17503_0_gram628_run0Rows.map Grid.ofRows
private theorem box17503_0_gram628_run0_eq : (box17503_0_gram624_right.bind (run row17503Orientation.signs 7 0x938191839381918391a451a4a371)) = box17503_0_gram628_run0 := by decide +kernel

private theorem box17503_0_gram628_run : box17503_0_gram624_right.bind (run row17503Orientation.signs 7 0x938191839381918391a451a4a371) = box17503_0_gram628_run0 :=
  box17503_0_gram628_run0_eq

private def box17503_0_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram628_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram628_left : Option (Grid 11) := box17503_0_gram628_leftRows.map Grid.ofRows
private theorem box17503_0_gram628_left_eq : splitChild? row17503Orientation.signs box17503_0_gram628_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram628_left := by decide +kernel

private def box17503_0_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram628_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram628_right : Option (Grid 11) := box17503_0_gram628_rightRows.map Grid.ofRows
private theorem box17503_0_gram628_right_eq : splitChild? row17503Orientation.signs box17503_0_gram628_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram628_right := by decide +kernel

private def box17503_0_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram628_left.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a193814381a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram629_run0 : Option (Grid 11) := box17503_0_gram629_run0Rows.map Grid.ofRows
private theorem box17503_0_gram629_run0_eq : (box17503_0_gram628_left.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a193814381a25175a853a891a851a884a1a381)) = box17503_0_gram629_run0 := by decide +kernel

private def box17503_0_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram629_run0.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a19381))).map Grid.toRows)
private def box17503_0_gram629_run8 : Option (Grid 11) := box17503_0_gram629_run8Rows.map Grid.ofRows
private theorem box17503_0_gram629_run8_eq : (box17503_0_gram629_run0.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a19381)) = box17503_0_gram629_run8 := by decide +kernel

private def box17503_0_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram629_run8.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a1))).map Grid.toRows)
private def box17503_0_gram629_run16 : Option (Grid 11) := box17503_0_gram629_run16Rows.map Grid.ofRows
private theorem box17503_0_gram629_run16_eq : (box17503_0_gram629_run8.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a1)) = box17503_0_gram629_run16 := by decide +kernel

private def box17503_0_gram629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram629_run16.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1))).map Grid.toRows)
private def box17503_0_gram629_run24 : Option (Grid 11) := box17503_0_gram629_run24Rows.map Grid.ofRows
private theorem box17503_0_gram629_run24_eq : (box17503_0_gram629_run16.bind (run row17503Orientation.signs 8 0x95323291938192312130321091a8219772969276a98591a4954397a192a1)) = box17503_0_gram629_run24 := by decide +kernel

private def box17503_0_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram629_run24.bind (run row17503Orientation.signs 7 0x95323291938192312130321091a8))).map Grid.toRows)
private def box17503_0_gram629_run32 : Option (Grid 11) := box17503_0_gram629_run32Rows.map Grid.ofRows
private theorem box17503_0_gram629_run32_eq : (box17503_0_gram629_run24.bind (run row17503Orientation.signs 7 0x95323291938192312130321091a8)) = box17503_0_gram629_run32 := by decide +kernel

private theorem box17503_0_gram629_run : box17503_0_gram628_left.bind (run row17503Orientation.signs 39 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a193814381a25175a853a891a851a884a1a381) = box17503_0_gram629_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a193814381a25175a853a891a851a884a1a381 box17503_0_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a19381 box17503_0_gram629_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a1 box17503_0_gram629_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x95323291938192312130321091a8219772969276a98591a4954397a192a1 box17503_0_gram629_run24_eq (box17503_0_gram629_run32_eq))))

def box17503_0_gram629 : Tree 11 := .close 39 0x95323291938192312130321091a8219772969276a98591a4954397a192a1a98193817251a98591a471a4954374a19381745191a8a985954375a154a193814381a25175a853a891a851a884a1a381
private theorem box17503_0_gram629_checked : box17503_0_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram628_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram629_run (by decide +kernel)

private def box17503_0_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram628_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081a25175a853a851a887a3a08384a1a381))).map Grid.toRows)
private def box17503_0_gram630_run0 : Option (Grid 11) := box17503_0_gram630_run0Rows.map Grid.ofRows
private theorem box17503_0_gram630_run0_eq : (box17503_0_gram628_right.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081a25175a853a851a887a3a08384a1a381)) = box17503_0_gram630_run0 := by decide +kernel

private def box17503_0_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram630_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081))).map Grid.toRows)
private def box17503_0_gram630_run8 : Option (Grid 11) := box17503_0_gram630_run8Rows.map Grid.ofRows
private theorem box17503_0_gram630_run8_eq : (box17503_0_gram630_run0.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081)) = box17503_0_gram630_run8 := by decide +kernel

private def box17503_0_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram630_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a0))).map Grid.toRows)
private def box17503_0_gram630_run16 : Option (Grid 11) := box17503_0_gram630_run16Rows.map Grid.ofRows
private theorem box17503_0_gram630_run16_eq : (box17503_0_gram630_run8.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a0)) = box17503_0_gram630_run16 := by decide +kernel

private def box17503_0_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram630_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a285))).map Grid.toRows)
private def box17503_0_gram630_run24 : Option (Grid 11) := box17503_0_gram630_run24Rows.map Grid.ofRows
private theorem box17503_0_gram630_run24_eq : (box17503_0_gram630_run16.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a285)) = box17503_0_gram630_run24 := by decide +kernel

private def box17503_0_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram630_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a1))).map Grid.toRows)
private def box17503_0_gram630_run32 : Option (Grid 11) := box17503_0_gram630_run32Rows.map Grid.ofRows
private theorem box17503_0_gram630_run32_eq : (box17503_0_gram630_run24.bind (run row17503Orientation.signs 8 0x5420421021a940989276a985a28597a49543905274a1)) = box17503_0_gram630_run32 := by decide +kernel

private def box17503_0_gram630_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram630_run32.bind (run row17503Orientation.signs 3 0x5420421021a9))).map Grid.toRows)
private def box17503_0_gram630_run40 : Option (Grid 11) := box17503_0_gram630_run40Rows.map Grid.ofRows
private theorem box17503_0_gram630_run40_eq : (box17503_0_gram630_run32.bind (run row17503Orientation.signs 3 0x5420421021a9)) = box17503_0_gram630_run40 := by decide +kernel

private theorem box17503_0_gram630_run : box17503_0_gram628_right.bind (run row17503Orientation.signs 43 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081a25175a853a851a887a3a08384a1a381) = box17503_0_gram630_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081a25175a853a851a887a3a08384a1a381 box17503_0_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081 box17503_0_gram630_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a0 box17503_0_gram630_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a285 box17503_0_gram630_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x5420421021a940989276a985a28597a49543905274a1 box17503_0_gram630_run32_eq (box17503_0_gram630_run40_eq)))))

def box17503_0_gram630 : Tree 11 := .close 43 0x5420421021a940989276a985a28597a49543905274a192a1a98193817251903182a09276a28597a491a471a474a174517251425182a050a8a985954375a154a140a14381a081a25175a853a851a887a3a08384a1a381
private theorem box17503_0_gram630_checked : box17503_0_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram628_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram630_run (by decide +kernel)

def box17503_0_gram628 : Tree 11 := .split 7 0x938191839381918391a451a4a371 8 10 (-77590166124593) box17503_0_gram629 box17503_0_gram630
private theorem box17503_0_gram628_checked : box17503_0_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram628_run box17503_0_gram628_left_eq box17503_0_gram628_right_eq box17503_0_gram629_checked box17503_0_gram630_checked

def box17503_0_gram624 : Tree 11 := .split 4 0x9381918393818031 1 10 (129615691845372) box17503_0_gram625 box17503_0_gram628
private theorem box17503_0_gram624_checked : box17503_0_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram623_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram624_run box17503_0_gram624_left_eq box17503_0_gram624_right_eq box17503_0_gram625_checked box17503_0_gram628_checked

private def box17503_0_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram623_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_0_gram631_run0 : Option (Grid 11) := box17503_0_gram631_run0Rows.map Grid.ofRows
private theorem box17503_0_gram631_run0_eq : (box17503_0_gram623_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_0_gram631_run0 := by decide +kernel

private theorem box17503_0_gram631_run : box17503_0_gram623_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_0_gram631_run0 :=
  box17503_0_gram631_run0_eq

private def box17503_0_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram631_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram631_left : Option (Grid 11) := box17503_0_gram631_leftRows.map Grid.ofRows
private theorem box17503_0_gram631_left_eq : splitChild? row17503Orientation.signs box17503_0_gram631_run0 0 0 1 10 (129615691845372) false = box17503_0_gram631_left := by decide +kernel

private def box17503_0_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram631_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram631_right : Option (Grid 11) := box17503_0_gram631_rightRows.map Grid.ofRows
private theorem box17503_0_gram631_right_eq : splitChild? row17503Orientation.signs box17503_0_gram631_run0 0 0 1 10 (129615691845372) true = box17503_0_gram631_right := by decide +kernel

private def box17503_0_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram631_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371))).map Grid.toRows)
private def box17503_0_gram632_run0 : Option (Grid 11) := box17503_0_gram632_run0Rows.map Grid.ofRows
private theorem box17503_0_gram632_run0_eq : (box17503_0_gram631_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371)) = box17503_0_gram632_run0 := by decide +kernel

private theorem box17503_0_gram632_run : box17503_0_gram631_left.bind (run row17503Orientation.signs 4 0x54a151a840a1a371) = box17503_0_gram632_run0 :=
  box17503_0_gram632_run0_eq

private def box17503_0_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram632_run0 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram632_left : Option (Grid 11) := box17503_0_gram632_leftRows.map Grid.ofRows
private theorem box17503_0_gram632_left_eq : splitChild? row17503Orientation.signs box17503_0_gram632_run0 0 0 8 10 (-77590166124593) false = box17503_0_gram632_left := by decide +kernel

private def box17503_0_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram632_run0 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram632_right : Option (Grid 11) := box17503_0_gram632_rightRows.map Grid.ofRows
private theorem box17503_0_gram632_right_eq : splitChild? row17503Orientation.signs box17503_0_gram632_run0 0 0 8 10 (-77590166124593) true = box17503_0_gram632_right := by decide +kernel

private def box17503_0_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram632_left.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a1938143817451a251a94175a853a891a851a884a1))).map Grid.toRows)
private def box17503_0_gram633_run0 : Option (Grid 11) := box17503_0_gram633_run0Rows.map Grid.ofRows
private theorem box17503_0_gram633_run0_eq : (box17503_0_gram632_left.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a1938143817451a251a94175a853a891a851a884a1)) = box17503_0_gram633_run0 := by decide +kernel

private def box17503_0_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram633_run0.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a193814381))).map Grid.toRows)
private def box17503_0_gram633_run8 : Option (Grid 11) := box17503_0_gram633_run8Rows.map Grid.ofRows
private theorem box17503_0_gram633_run8_eq : (box17503_0_gram633_run0.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a193814381)) = box17503_0_gram633_run8 := by decide +kernel

private def box17503_0_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram633_run8.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a495439381))).map Grid.toRows)
private def box17503_0_gram633_run16 : Option (Grid 11) := box17503_0_gram633_run16Rows.map Grid.ofRows
private theorem box17503_0_gram633_run16_eq : (box17503_0_gram633_run8.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a495439381)) = box17503_0_gram633_run16 := by decide +kernel

private def box17503_0_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram633_run16.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a1))).map Grid.toRows)
private def box17503_0_gram633_run24 : Option (Grid 11) := box17503_0_gram633_run24Rows.map Grid.ofRows
private theorem box17503_0_gram633_run24_eq : (box17503_0_gram633_run16.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a1)) = box17503_0_gram633_run24 := by decide +kernel

private def box17503_0_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram633_run24.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391))).map Grid.toRows)
private def box17503_0_gram633_run32 : Option (Grid 11) := box17503_0_gram633_run32Rows.map Grid.ofRows
private theorem box17503_0_gram633_run32_eq : (box17503_0_gram633_run24.bind (run row17503Orientation.signs 8 0x321032a8a3872187729687a582a587a392a1a391)) = box17503_0_gram633_run32 := by decide +kernel

private def box17503_0_gram633_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram633_run32.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_0_gram633_run40 : Option (Grid 11) := box17503_0_gram633_run40Rows.map Grid.ofRows
private theorem box17503_0_gram633_run40_eq : (box17503_0_gram633_run32.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_0_gram633_run40 := by decide +kernel

private theorem box17503_0_gram633_run : box17503_0_gram632_left.bind (run row17503Orientation.signs 42 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a1938143817451a251a94175a853a891a851a884a1) = box17503_0_gram633_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a1938143817451a251a94175a853a891a851a884a1 box17503_0_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a193814381 box17503_0_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a495439381 box17503_0_gram633_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a1 box17503_0_gram633_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a8a3872187729687a582a587a392a1a391 box17503_0_gram633_run32_eq (box17503_0_gram633_run40_eq)))))

def box17503_0_gram633 : Tree 11 := .close 42 0x321032a8a3872187729687a582a587a392a1a391a271a941752191a87296a98591a497a192a1a94195a891a8a98591a49543938191a8a98571a4954374a154a1938143817451a251a94175a853a891a851a884a1
private theorem box17503_0_gram633_checked : box17503_0_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram632_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram633_run (by decide +kernel)

private def box17503_0_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram632_right.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a1938143817451a25175a853a891a851a884a1))).map Grid.toRows)
private def box17503_0_gram634_run0 : Option (Grid 11) := box17503_0_gram634_run0Rows.map Grid.ofRows
private theorem box17503_0_gram634_run0_eq : (box17503_0_gram632_right.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a1938143817451a25175a853a891a851a884a1)) = box17503_0_gram634_run0 := by decide +kernel

private def box17503_0_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram634_run0.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a19381))).map Grid.toRows)
private def box17503_0_gram634_run8 : Option (Grid 11) := box17503_0_gram634_run8Rows.map Grid.ofRows
private theorem box17503_0_gram634_run8_eq : (box17503_0_gram634_run0.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a19381)) = box17503_0_gram634_run8 := by decide +kernel

private def box17503_0_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram634_run8.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8))).map Grid.toRows)
private def box17503_0_gram634_run16 : Option (Grid 11) := box17503_0_gram634_run16Rows.map Grid.ofRows
private theorem box17503_0_gram634_run16_eq : (box17503_0_gram634_run8.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8)) = box17503_0_gram634_run16 := by decide +kernel

private def box17503_0_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram634_run16.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4))).map Grid.toRows)
private def box17503_0_gram634_run24 : Option (Grid 11) := box17503_0_gram634_run24Rows.map Grid.ofRows
private theorem box17503_0_gram634_run24_eq : (box17503_0_gram634_run16.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4)) = box17503_0_gram634_run24 := by decide +kernel

private def box17503_0_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram634_run24.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a1))).map Grid.toRows)
private def box17503_0_gram634_run32 : Option (Grid 11) := box17503_0_gram634_run32Rows.map Grid.ofRows
private theorem box17503_0_gram634_run32_eq : (box17503_0_gram634_run24.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a1)) = box17503_0_gram634_run32 := by decide +kernel

private def box17503_0_gram634_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram634_run32.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098))).map Grid.toRows)
private def box17503_0_gram634_run40 : Option (Grid 11) := box17503_0_gram634_run40Rows.map Grid.ofRows
private theorem box17503_0_gram634_run40_eq : (box17503_0_gram634_run32.bind (run row17503Orientation.signs 8 0xa5415421213051204210321021a94098)) = box17503_0_gram634_run40 := by decide +kernel

private theorem box17503_0_gram634_run : box17503_0_gram632_right.bind (run row17503Orientation.signs 48 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a1938143817451a25175a853a891a851a884a1) = box17503_0_gram634_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a1938143817451a25175a853a891a851a884a1 box17503_0_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a19381 box17503_0_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8 box17503_0_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4 box17503_0_gram634_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa5415421213051204210321021a94098219772969276a98591a49543905297a1 box17503_0_gram634_run32_eq (box17503_0_gram634_run40_eq)))))

def box17503_0_gram634 : Tree 11 := .close 48 0xa5415421213051204210321021a94098219772969276a98591a49543905297a192a19381a94191a89276a98597a491a4954374a1938172514251903191a850a8a98571a49543504375a174a154a1938143817451a25175a853a891a851a884a1
private theorem box17503_0_gram634_checked : box17503_0_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram632_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram634_run (by decide +kernel)

def box17503_0_gram632 : Tree 11 := .split 4 0x54a151a840a1a371 8 10 (-77590166124593) box17503_0_gram633 box17503_0_gram634
private theorem box17503_0_gram632_checked : box17503_0_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram631_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram632_run box17503_0_gram632_left_eq box17503_0_gram632_right_eq box17503_0_gram633_checked box17503_0_gram634_checked

private def box17503_0_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram631_right.bind (run row17503Orientation.signs 8 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_0_gram635_run0 : Option (Grid 11) := box17503_0_gram635_run0Rows.map Grid.ofRows
private theorem box17503_0_gram635_run0_eq : (box17503_0_gram631_right.bind (run row17503Orientation.signs 8 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371)) = box17503_0_gram635_run0 := by decide +kernel

private def box17503_0_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram635_run0.bind (run row17503Orientation.signs 6 0x9543504354a19381438153a8))).map Grid.toRows)
private def box17503_0_gram635_run8 : Option (Grid 11) := box17503_0_gram635_run8Rows.map Grid.ofRows
private theorem box17503_0_gram635_run8_eq : (box17503_0_gram635_run0.bind (run row17503Orientation.signs 6 0x9543504354a19381438153a8)) = box17503_0_gram635_run8 := by decide +kernel

private theorem box17503_0_gram635_run : box17503_0_gram631_right.bind (run row17503Orientation.signs 14 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371) = box17503_0_gram635_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371 box17503_0_gram635_run0_eq (box17503_0_gram635_run8_eq)

private def box17503_0_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram635_run8 0 0 8 10 (-77590166124593) false).map Grid.toRows)
private def box17503_0_gram635_left : Option (Grid 11) := box17503_0_gram635_leftRows.map Grid.ofRows
private theorem box17503_0_gram635_left_eq : splitChild? row17503Orientation.signs box17503_0_gram635_run8 0 0 8 10 (-77590166124593) false = box17503_0_gram635_left := by decide +kernel

private def box17503_0_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram635_run8 0 0 8 10 (-77590166124593) true).map Grid.toRows)
private def box17503_0_gram635_right : Option (Grid 11) := box17503_0_gram635_rightRows.map Grid.ofRows
private theorem box17503_0_gram635_right_eq : splitChild? row17503Orientation.signs box17503_0_gram635_run8 0 0 8 10 (-77590166124593) true = box17503_0_gram635_right := by decide +kernel

private def box17503_0_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram635_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a193817451a25175a853a891a851a8a985))).map Grid.toRows)
private def box17503_0_gram636_run0 : Option (Grid 11) := box17503_0_gram636_run0Rows.map Grid.ofRows
private theorem box17503_0_gram636_run0_eq : (box17503_0_gram635_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a193817451a25175a853a891a851a8a985)) = box17503_0_gram636_run0 := by decide +kernel

private def box17503_0_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram636_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a1))).map Grid.toRows)
private def box17503_0_gram636_run8 : Option (Grid 11) := box17503_0_gram636_run8Rows.map Grid.ofRows
private theorem box17503_0_gram636_run8_eq : (box17503_0_gram636_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a1)) = box17503_0_gram636_run8 := by decide +kernel

private def box17503_0_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram636_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a941))).map Grid.toRows)
private def box17503_0_gram636_run16 : Option (Grid 11) := box17503_0_gram636_run16Rows.map Grid.ofRows
private theorem box17503_0_gram636_run16_eq : (box17503_0_gram636_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a4a194a39193817251a941)) = box17503_0_gram636_run16 := by decide +kernel

private def box17503_0_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram636_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_0_gram636_run24 : Option (Grid 11) := box17503_0_gram636_run24Rows.map Grid.ofRows
private theorem box17503_0_gram636_run24_eq : (box17503_0_gram636_run16.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_0_gram636_run24 := by decide +kernel

private theorem box17503_0_gram636_run : box17503_0_gram635_left.bind (run row17503Orientation.signs 28 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a193817451a25175a853a891a851a8a985) = box17503_0_gram636_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a193817451a25175a853a891a851a8a985 box17503_0_gram636_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a1 box17503_0_gram636_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a8927697a491a4a194a39193817251a941 box17503_0_gram636_run16_eq (box17503_0_gram636_run24_eq)))

def box17503_0_gram636 : Tree 11 := .close 28 0x321032a921a993a8927697a491a4a194a39193817251a94191a8a98591a471a4954375a174a154a193817451a25175a853a891a851a8a985
private theorem box17503_0_gram636_checked : box17503_0_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram635_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram636_run (by decide +kernel)

private def box17503_0_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram635_right.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985))).map Grid.toRows)
private def box17503_0_gram637_run0 : Option (Grid 11) := box17503_0_gram637_run0Rows.map Grid.ofRows
private theorem box17503_0_gram637_run0_eq : (box17503_0_gram635_right.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985)) = box17503_0_gram637_run0 := by decide +kernel

private def box17503_0_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram637_run0.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a49543))).map Grid.toRows)
private def box17503_0_gram637_run8 : Option (Grid 11) := box17503_0_gram637_run8Rows.map Grid.ofRows
private theorem box17503_0_gram637_run8_eq : (box17503_0_gram637_run0.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a49543)) = box17503_0_gram637_run8 := by decide +kernel

private def box17503_0_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram637_run8.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391))).map Grid.toRows)
private def box17503_0_gram637_run16 : Option (Grid 11) := box17503_0_gram637_run16Rows.map Grid.ofRows
private theorem box17503_0_gram637_run16_eq : (box17503_0_gram637_run8.bind (run row17503Orientation.signs 8 0x931093a891a8a98591a4905292a1a391)) = box17503_0_gram637_run16 := by decide +kernel

private theorem box17503_0_gram637_run : box17503_0_gram635_right.bind (run row17503Orientation.signs 24 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985) = box17503_0_gram637_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985 box17503_0_gram637_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a49543 box17503_0_gram637_run8_eq (box17503_0_gram637_run16_eq))

def box17503_0_gram637 : Tree 11 := .close 24 0x931093a891a8a98591a4905292a1a391a941903195a893a891a8a98591a4954354a1a251a94153a891a851a850a8a985
private theorem box17503_0_gram637_checked : box17503_0_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram635_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram637_run (by decide +kernel)

def box17503_0_gram635 : Tree 11 := .split 14 0x9543504354a19381438153a891a851a891a451a484a140a1a081a371 8 10 (-77590166124593) box17503_0_gram636 box17503_0_gram637
private theorem box17503_0_gram635_checked : box17503_0_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram631_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram635_run box17503_0_gram635_left_eq box17503_0_gram635_right_eq box17503_0_gram636_checked box17503_0_gram637_checked

def box17503_0_gram631 : Tree 11 := .split 3 0xa08184318031 1 10 (129615691845372) box17503_0_gram632 box17503_0_gram635
private theorem box17503_0_gram631_checked : box17503_0_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram623_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram631_run box17503_0_gram631_left_eq box17503_0_gram631_right_eq box17503_0_gram632_checked box17503_0_gram635_checked

def box17503_0_gram623 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram624 box17503_0_gram631
private theorem box17503_0_gram623_checked : box17503_0_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram622_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram623_run box17503_0_gram623_left_eq box17503_0_gram623_right_eq box17503_0_gram624_checked box17503_0_gram631_checked

private theorem box17503_0_gram638_run : box17503_0_gram622_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram622_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram622_right

private def box17503_0_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_right 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram638_left : Option (Grid 11) := box17503_0_gram638_leftRows.map Grid.ofRows
private theorem box17503_0_gram638_left_eq : splitChild? row17503Orientation.signs box17503_0_gram622_right 0 0 1 8 (169508286910362) false = box17503_0_gram638_left := by decide +kernel

private def box17503_0_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram622_right 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram638_right : Option (Grid 11) := box17503_0_gram638_rightRows.map Grid.ofRows
private theorem box17503_0_gram638_right_eq : splitChild? row17503Orientation.signs box17503_0_gram622_right 0 0 1 8 (169508286910362) true = box17503_0_gram638_right := by decide +kernel

private def box17503_0_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram638_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_0_gram639_run0 : Option (Grid 11) := box17503_0_gram639_run0Rows.map Grid.ofRows
private theorem box17503_0_gram639_run0_eq : (box17503_0_gram638_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_0_gram639_run0 := by decide +kernel

private theorem box17503_0_gram639_run : box17503_0_gram638_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_0_gram639_run0 :=
  box17503_0_gram639_run0_eq

private def box17503_0_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram639_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram639_left : Option (Grid 11) := box17503_0_gram639_leftRows.map Grid.ofRows
private theorem box17503_0_gram639_left_eq : splitChild? row17503Orientation.signs box17503_0_gram639_run0 0 0 1 10 (129615691845372) false = box17503_0_gram639_left := by decide +kernel

private def box17503_0_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram639_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram639_right : Option (Grid 11) := box17503_0_gram639_rightRows.map Grid.ofRows
private theorem box17503_0_gram639_right_eq : splitChild? row17503Orientation.signs box17503_0_gram639_run0 0 0 1 10 (129615691845372) true = box17503_0_gram639_right := by decide +kernel

private def box17503_0_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram639_left.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381a25151a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_0_gram640_run0 : Option (Grid 11) := box17503_0_gram640_run0Rows.map Grid.ofRows
private theorem box17503_0_gram640_run0_eq : (box17503_0_gram639_left.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381a25151a8918487a384a1a381a081a371)) = box17503_0_gram640_run0 := by decide +kernel

private def box17503_0_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram640_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381))).map Grid.toRows)
private def box17503_0_gram640_run8 : Option (Grid 11) := box17503_0_gram640_run8Rows.map Grid.ofRows
private theorem box17503_0_gram640_run8_eq : (box17503_0_gram640_run0.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381)) = box17503_0_gram640_run8 := by decide +kernel

private def box17503_0_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram640_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a4))).map Grid.toRows)
private def box17503_0_gram640_run16 : Option (Grid 11) := box17503_0_gram640_run16Rows.map Grid.ofRows
private theorem box17503_0_gram640_run16_eq : (box17503_0_gram640_run8.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a4)) = box17503_0_gram640_run16 := by decide +kernel

private def box17503_0_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram640_run16.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285))).map Grid.toRows)
private def box17503_0_gram640_run24 : Option (Grid 11) := box17503_0_gram640_run24Rows.map Grid.ofRows
private theorem box17503_0_gram640_run24_eq : (box17503_0_gram640_run16.bind (run row17503Orientation.signs 8 0xa9212130a210321021a99276a2857285)) = box17503_0_gram640_run24 := by decide +kernel

private theorem box17503_0_gram640_run : box17503_0_gram639_left.bind (run row17503Orientation.signs 32 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381a25151a8918487a384a1a381a081a371) = box17503_0_gram640_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381a25151a8918487a384a1a381a081a371 box17503_0_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381 box17503_0_gram640_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a4 box17503_0_gram640_run16_eq (box17503_0_gram640_run24_eq)))

def box17503_0_gram640 : Tree 11 := .close 32 0xa9212130a210321021a99276a2857285a97475a174a1978182a021a0a28571a49183745182a075a8a08787a154a19381a25151a8918487a384a1a381a081a371
private theorem box17503_0_gram640_checked : box17503_0_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram639_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram640_run (by decide +kernel)

private def box17503_0_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram639_right.bind (run row17503Orientation.signs 8 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381a25151a891a451a484a1a081a371a041))).map Grid.toRows)
private def box17503_0_gram641_run0 : Option (Grid 11) := box17503_0_gram641_run0Rows.map Grid.ofRows
private theorem box17503_0_gram641_run0_eq : (box17503_0_gram639_right.bind (run row17503Orientation.signs 8 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381a25151a891a451a484a1a081a371a041)) = box17503_0_gram641_run0 := by decide +kernel

private def box17503_0_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram641_run0.bind (run row17503Orientation.signs 8 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381))).map Grid.toRows)
private def box17503_0_gram641_run8 : Option (Grid 11) := box17503_0_gram641_run8Rows.map Grid.ofRows
private theorem box17503_0_gram641_run8_eq : (box17503_0_gram641_run0.bind (run row17503Orientation.signs 8 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381)) = box17503_0_gram641_run8 := by decide +kernel

private def box17503_0_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram641_run8.bind (run row17503Orientation.signs 7 0x903182a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_0_gram641_run16 : Option (Grid 11) := box17503_0_gram641_run16Rows.map Grid.ofRows
private theorem box17503_0_gram641_run16_eq : (box17503_0_gram641_run8.bind (run row17503Orientation.signs 7 0x903182a0a2859183938182a0a285)) = box17503_0_gram641_run16 := by decide +kernel

private theorem box17503_0_gram641_run : box17503_0_gram639_right.bind (run row17503Orientation.signs 23 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381a25151a891a451a484a1a081a371a041) = box17503_0_gram641_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381a25151a891a451a484a1a081a371a041 box17503_0_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381 box17503_0_gram641_run8_eq (box17503_0_gram641_run16_eq))

private def box17503_0_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram641_run16 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram641_left : Option (Grid 11) := box17503_0_gram641_leftRows.map Grid.ofRows
private theorem box17503_0_gram641_left_eq : splitChild? row17503Orientation.signs box17503_0_gram641_run16 0 0 8 10 (-51577403264203) false = box17503_0_gram641_left := by decide +kernel

private def box17503_0_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram641_run16 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram641_right : Option (Grid 11) := box17503_0_gram641_rightRows.map Grid.ofRows
private theorem box17503_0_gram641_right_eq : splitChild? row17503Orientation.signs box17503_0_gram641_run16 0 0 8 10 (-51577403264203) true = box17503_0_gram641_right := by decide +kernel

private def box17503_0_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram641_left.bind (run row17503Orientation.signs 8 0x725153a871a475a174a1a37171a487a174a1745187a575a154a121a075a851a8a28587a3))).map Grid.toRows)
private def box17503_0_gram642_run0 : Option (Grid 11) := box17503_0_gram642_run0Rows.map Grid.ofRows
private theorem box17503_0_gram642_run0_eq : (box17503_0_gram641_left.bind (run row17503Orientation.signs 8 0x725153a871a475a174a1a37171a487a174a1745187a575a154a121a075a851a8a28587a3)) = box17503_0_gram642_run0 := by decide +kernel

private def box17503_0_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram642_run0.bind (run row17503Orientation.signs 8 0x725153a871a475a174a1a37171a487a174a17451))).map Grid.toRows)
private def box17503_0_gram642_run8 : Option (Grid 11) := box17503_0_gram642_run8Rows.map Grid.ofRows
private theorem box17503_0_gram642_run8_eq : (box17503_0_gram642_run0.bind (run row17503Orientation.signs 8 0x725153a871a475a174a1a37171a487a174a17451)) = box17503_0_gram642_run8 := by decide +kernel

private def box17503_0_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram642_run8.bind (run row17503Orientation.signs 2 0x725153a8))).map Grid.toRows)
private def box17503_0_gram642_run16 : Option (Grid 11) := box17503_0_gram642_run16Rows.map Grid.ofRows
private theorem box17503_0_gram642_run16_eq : (box17503_0_gram642_run8.bind (run row17503Orientation.signs 2 0x725153a8)) = box17503_0_gram642_run16 := by decide +kernel

private theorem box17503_0_gram642_run : box17503_0_gram641_left.bind (run row17503Orientation.signs 18 0x725153a871a475a174a1a37171a487a174a1745187a575a154a121a075a851a8a28587a3) = box17503_0_gram642_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x725153a871a475a174a1a37171a487a174a1745187a575a154a121a075a851a8a28587a3 box17503_0_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x725153a871a475a174a1a37171a487a174a17451 box17503_0_gram642_run8_eq (box17503_0_gram642_run16_eq))

private def box17503_0_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram642_run16 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram642_left : Option (Grid 11) := box17503_0_gram642_leftRows.map Grid.ofRows
private theorem box17503_0_gram642_left_eq : splitChild? row17503Orientation.signs box17503_0_gram642_run16 0 0 1 8 (156938630867369) false = box17503_0_gram642_left := by decide +kernel

private def box17503_0_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram642_run16 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram642_right : Option (Grid 11) := box17503_0_gram642_rightRows.map Grid.ofRows
private theorem box17503_0_gram642_right_eq : splitChild? row17503Orientation.signs box17503_0_gram642_run16 0 0 1 8 (156938630867369) true = box17503_0_gram642_right := by decide +kernel

private def box17503_0_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram642_left.bind (run row17503Orientation.signs 8 0x504254a142a1408142a021a051a850a8429882a7729692769285954387a184a1978193814381a0818031))).map Grid.toRows)
private def box17503_0_gram643_run0 : Option (Grid 11) := box17503_0_gram643_run0Rows.map Grid.ofRows
private theorem box17503_0_gram643_run0_eq : (box17503_0_gram642_left.bind (run row17503Orientation.signs 8 0x504254a142a1408142a021a051a850a8429882a7729692769285954387a184a1978193814381a0818031)) = box17503_0_gram643_run0 := by decide +kernel

private def box17503_0_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram643_run0.bind (run row17503Orientation.signs 8 0x504254a142a1408142a021a051a850a8429882a7729692769285))).map Grid.toRows)
private def box17503_0_gram643_run8 : Option (Grid 11) := box17503_0_gram643_run8Rows.map Grid.ofRows
private theorem box17503_0_gram643_run8_eq : (box17503_0_gram643_run0.bind (run row17503Orientation.signs 8 0x504254a142a1408142a021a051a850a8429882a7729692769285)) = box17503_0_gram643_run8 := by decide +kernel

private def box17503_0_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram643_run8.bind (run row17503Orientation.signs 5 0x504254a142a1408142a0))).map Grid.toRows)
private def box17503_0_gram643_run16 : Option (Grid 11) := box17503_0_gram643_run16Rows.map Grid.ofRows
private theorem box17503_0_gram643_run16_eq : (box17503_0_gram643_run8.bind (run row17503Orientation.signs 5 0x504254a142a1408142a0)) = box17503_0_gram643_run16 := by decide +kernel

private theorem box17503_0_gram643_run : box17503_0_gram642_left.bind (run row17503Orientation.signs 21 0x504254a142a1408142a021a051a850a8429882a7729692769285954387a184a1978193814381a0818031) = box17503_0_gram643_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x504254a142a1408142a021a051a850a8429882a7729692769285954387a184a1978193814381a0818031 box17503_0_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x504254a142a1408142a021a051a850a8429882a7729692769285 box17503_0_gram643_run8_eq (box17503_0_gram643_run16_eq))

def box17503_0_gram643 : Tree 11 := .close 21 0x504254a142a1408142a021a051a850a8429882a7729692769285954387a184a1978193814381a0818031
private theorem box17503_0_gram643_checked : box17503_0_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram643_run (by decide +kernel)

private def box17503_0_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram642_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a19381a0818031))).map Grid.toRows)
private def box17503_0_gram644_run0 : Option (Grid 11) := box17503_0_gram644_run0Rows.map Grid.ofRows
private theorem box17503_0_gram644_run0_eq : (box17503_0_gram642_right.bind (run row17503Orientation.signs 8 0x8094905292a14081a94121a050a891849183954384a19381a0818031)) = box17503_0_gram644_run0 := by decide +kernel

private def box17503_0_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram644_run0.bind (run row17503Orientation.signs 6 0x8094905292a14081a94121a0))).map Grid.toRows)
private def box17503_0_gram644_run8 : Option (Grid 11) := box17503_0_gram644_run8Rows.map Grid.ofRows
private theorem box17503_0_gram644_run8_eq : (box17503_0_gram644_run0.bind (run row17503Orientation.signs 6 0x8094905292a14081a94121a0)) = box17503_0_gram644_run8 := by decide +kernel

private theorem box17503_0_gram644_run : box17503_0_gram642_right.bind (run row17503Orientation.signs 14 0x8094905292a14081a94121a050a891849183954384a19381a0818031) = box17503_0_gram644_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a14081a94121a050a891849183954384a19381a0818031 box17503_0_gram644_run0_eq (box17503_0_gram644_run8_eq)

def box17503_0_gram644 : Tree 11 := .close 14 0x8094905292a14081a94121a050a891849183954384a19381a0818031
private theorem box17503_0_gram644_checked : box17503_0_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram644_run (by decide +kernel)

def box17503_0_gram642 : Tree 11 := .split 18 0x725153a871a475a174a1a37171a487a174a1745187a575a154a121a075a851a8a28587a3 1 8 (156938630867369) box17503_0_gram643 box17503_0_gram644
private theorem box17503_0_gram642_checked : box17503_0_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram642_run box17503_0_gram642_left_eq box17503_0_gram642_right_eq box17503_0_gram643_checked box17503_0_gram644_checked

private def box17503_0_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram641_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a853a851a8a285918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram645_run0 : Option (Grid 11) := box17503_0_gram645_run0Rows.map Grid.ofRows
private theorem box17503_0_gram645_run0_eq : (box17503_0_gram641_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a853a851a8a285918487a384a1a381a081)) = box17503_0_gram645_run0 := by decide +kernel

private def box17503_0_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram645_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a8))).map Grid.toRows)
private def box17503_0_gram645_run8 : Option (Grid 11) := box17503_0_gram645_run8Rows.map Grid.ofRows
private theorem box17503_0_gram645_run8_eq : (box17503_0_gram645_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a8)) = box17503_0_gram645_run8 := by decide +kernel

private def box17503_0_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram645_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285))).map Grid.toRows)
private def box17503_0_gram645_run16 : Option (Grid 11) := box17503_0_gram645_run16Rows.map Grid.ofRows
private theorem box17503_0_gram645_run16_eq : (box17503_0_gram645_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927697a491a4a98272a8a2859285)) = box17503_0_gram645_run16 := by decide +kernel

private def box17503_0_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram645_run16.bind (run row17503Orientation.signs 3 0x21a72197a287))).map Grid.toRows)
private def box17503_0_gram645_run24 : Option (Grid 11) := box17503_0_gram645_run24Rows.map Grid.ofRows
private theorem box17503_0_gram645_run24_eq : (box17503_0_gram645_run16.bind (run row17503Orientation.signs 3 0x21a72197a287)) = box17503_0_gram645_run24 := by decide +kernel

private theorem box17503_0_gram645_run : box17503_0_gram641_right.bind (run row17503Orientation.signs 27 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a853a851a8a285918487a384a1a381a081) = box17503_0_gram645_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a853a851a8a285918487a384a1a381a081 box17503_0_gram645_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a8 box17503_0_gram645_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a72197a2877296927697a491a4a98272a8a2859285 box17503_0_gram645_run16_eq (box17503_0_gram645_run24_eq)))

def box17503_0_gram645 : Tree 11 := .close 27 0x21a72197a2877296927697a491a4a98272a8a2859285954387a174a154a19381745182a075a853a851a8a285918487a384a1a381a081
private theorem box17503_0_gram645_checked : box17503_0_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram641_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram645_run (by decide +kernel)

def box17503_0_gram641 : Tree 11 := .split 23 0x903182a0a2859183938182a0a2859183938182a0a285918382a054a14381a25151a891a451a484a1a081a371a041 8 10 (-51577403264203) box17503_0_gram642 box17503_0_gram645
private theorem box17503_0_gram641_checked : box17503_0_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram639_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram641_run box17503_0_gram641_left_eq box17503_0_gram641_right_eq box17503_0_gram642_checked box17503_0_gram645_checked

def box17503_0_gram639 : Tree 11 := .split 3 0xa083a3818031 1 10 (129615691845372) box17503_0_gram640 box17503_0_gram641
private theorem box17503_0_gram639_checked : box17503_0_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram638_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram639_run box17503_0_gram639_left_eq box17503_0_gram639_right_eq box17503_0_gram640_checked box17503_0_gram641_checked

private def box17503_0_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram638_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191839381918384318031))).map Grid.toRows)
private def box17503_0_gram646_run0 : Option (Grid 11) := box17503_0_gram646_run0Rows.map Grid.ofRows
private theorem box17503_0_gram646_run0_eq : (box17503_0_gram638_right.bind (run row17503Orientation.signs 8 0x9183938191839381918393819183938191839381918384318031)) = box17503_0_gram646_run0 := by decide +kernel

private def box17503_0_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram646_run0.bind (run row17503Orientation.signs 5 0x91839381918393819183))).map Grid.toRows)
private def box17503_0_gram646_run8 : Option (Grid 11) := box17503_0_gram646_run8Rows.map Grid.ofRows
private theorem box17503_0_gram646_run8_eq : (box17503_0_gram646_run0.bind (run row17503Orientation.signs 5 0x91839381918393819183)) = box17503_0_gram646_run8 := by decide +kernel

private theorem box17503_0_gram646_run : box17503_0_gram638_right.bind (run row17503Orientation.signs 13 0x9183938191839381918393819183938191839381918384318031) = box17503_0_gram646_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9183938191839381918393819183938191839381918384318031 box17503_0_gram646_run0_eq (box17503_0_gram646_run8_eq)

private def box17503_0_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram646_run8 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram646_left : Option (Grid 11) := box17503_0_gram646_leftRows.map Grid.ofRows
private theorem box17503_0_gram646_left_eq : splitChild? row17503Orientation.signs box17503_0_gram646_run8 0 0 1 10 (129615691845372) false = box17503_0_gram646_left := by decide +kernel

private def box17503_0_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram646_run8 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram646_right : Option (Grid 11) := box17503_0_gram646_rightRows.map Grid.ofRows
private theorem box17503_0_gram646_right_eq : splitChild? row17503Orientation.signs box17503_0_gram646_run8 0 0 1 10 (129615691845372) true = box17503_0_gram646_right := by decide +kernel

private def box17503_0_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram646_left.bind (run row17503Orientation.signs 6 0x54a1438151a884a1a9419031))).map Grid.toRows)
private def box17503_0_gram647_run0 : Option (Grid 11) := box17503_0_gram647_run0Rows.map Grid.ofRows
private theorem box17503_0_gram647_run0_eq : (box17503_0_gram646_left.bind (run row17503Orientation.signs 6 0x54a1438151a884a1a9419031)) = box17503_0_gram647_run0 := by decide +kernel

private theorem box17503_0_gram647_run : box17503_0_gram646_left.bind (run row17503Orientation.signs 6 0x54a1438151a884a1a9419031) = box17503_0_gram647_run0 :=
  box17503_0_gram647_run0_eq

private def box17503_0_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram647_run0 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram647_left : Option (Grid 11) := box17503_0_gram647_leftRows.map Grid.ofRows
private theorem box17503_0_gram647_left_eq : splitChild? row17503Orientation.signs box17503_0_gram647_run0 0 0 8 10 (-51577403264203) false = box17503_0_gram647_left := by decide +kernel

private def box17503_0_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram647_run0 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram647_right : Option (Grid 11) := box17503_0_gram647_rightRows.map Grid.ofRows
private theorem box17503_0_gram647_right_eq : splitChild? row17503Orientation.signs box17503_0_gram647_run0 0 0 8 10 (-51577403264203) true = box17503_0_gram647_right := by decide +kernel

private def box17503_0_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram647_left.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a187a571a475a174a1745151a884a1a081))).map Grid.toRows)
private def box17503_0_gram648_run0 : Option (Grid 11) := box17503_0_gram648_run0Rows.map Grid.ofRows
private theorem box17503_0_gram648_run0_eq : (box17503_0_gram647_left.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a187a571a475a174a1745151a884a1a081)) = box17503_0_gram648_run0 := by decide +kernel

private def box17503_0_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram648_run0.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a1))).map Grid.toRows)
private def box17503_0_gram648_run8 : Option (Grid 11) := box17503_0_gram648_run8Rows.map Grid.ofRows
private theorem box17503_0_gram648_run8_eq : (box17503_0_gram648_run0.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a1)) = box17503_0_gram648_run8 := by decide +kernel

private def box17503_0_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram648_run8.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a0879276657172517031))).map Grid.toRows)
private def box17503_0_gram648_run16 : Option (Grid 11) := box17503_0_gram648_run16Rows.map Grid.ofRows
private theorem box17503_0_gram648_run16_eq : (box17503_0_gram648_run8.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a0879276657172517031)) = box17503_0_gram648_run16 := by decide +kernel

private def box17503_0_gram648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram648_run16.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a9404098908490626052))).map Grid.toRows)
private def box17503_0_gram648_run24 : Option (Grid 11) := box17503_0_gram648_run24Rows.map Grid.ofRows
private theorem box17503_0_gram648_run24_eq : (box17503_0_gram648_run16.bind (run row17503Orientation.signs 8 0xa094a984908440a1a0418490a980a9404098908490626052)) = box17503_0_gram648_run24 := by decide +kernel

private def box17503_0_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram648_run24.bind (run row17503Orientation.signs 4 0xa094a984908440a1))).map Grid.toRows)
private def box17503_0_gram648_run32 : Option (Grid 11) := box17503_0_gram648_run32Rows.map Grid.ofRows
private theorem box17503_0_gram648_run32_eq : (box17503_0_gram648_run24.bind (run row17503Orientation.signs 4 0xa094a984908440a1)) = box17503_0_gram648_run32 := by decide +kernel

private theorem box17503_0_gram648_run : box17503_0_gram647_left.bind (run row17503Orientation.signs 36 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a187a571a475a174a1745151a884a1a081) = box17503_0_gram648_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a187a571a475a174a1745151a884a1a081 box17503_0_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a1 box17503_0_gram648_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a0879276657172517031 box17503_0_gram648_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa094a984908440a1a0418490a980a9404098908490626052 box17503_0_gram648_run24_eq (box17503_0_gram648_run32_eq))))

def box17503_0_gram648 : Tree 11 := .close 36 0xa094a984908440a1a0418490a980a940409890849062605240a190a850a8a087927665717251703175a861947083873164a797a487a174a187a571a475a174a1745151a884a1a081
private theorem box17503_0_gram648_checked : box17503_0_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram647_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram648_run (by decide +kernel)

private def box17503_0_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram647_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a571a475a174a154a17451a25151a8a381))).map Grid.toRows)
private def box17503_0_gram649_run0 : Option (Grid 11) := box17503_0_gram649_run0Rows.map Grid.ofRows
private theorem box17503_0_gram649_run0_eq : (box17503_0_gram647_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a571a475a174a154a17451a25151a8a381)) = box17503_0_gram649_run0 := by decide +kernel

private def box17503_0_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram649_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a5))).map Grid.toRows)
private def box17503_0_gram649_run8 : Option (Grid 11) := box17503_0_gram649_run8Rows.map Grid.ofRows
private theorem box17503_0_gram649_run8_eq : (box17503_0_gram649_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a5)) = box17503_0_gram649_run8 := by decide +kernel

private def box17503_0_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram649_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a9859183))).map Grid.toRows)
private def box17503_0_gram649_run16 : Option (Grid 11) := box17503_0_gram649_run16Rows.map Grid.ofRows
private theorem box17503_0_gram649_run16_eq : (box17503_0_gram649_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8927697a47251a94175a8a9859183)) = box17503_0_gram649_run16 := by decide +kernel

private def box17503_0_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram649_run16.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_0_gram649_run24 : Option (Grid 11) := box17503_0_gram649_run24Rows.map Grid.ofRows
private theorem box17503_0_gram649_run24_eq : (box17503_0_gram649_run16.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_0_gram649_run24 := by decide +kernel

private theorem box17503_0_gram649_run : box17503_0_gram647_right.bind (run row17503Orientation.signs 27 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a571a475a174a154a17451a25151a8a381) = box17503_0_gram649_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a571a475a174a154a17451a25151a8a381 box17503_0_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a5 box17503_0_gram649_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8927697a47251a94175a8a9859183 box17503_0_gram649_run16_eq (box17503_0_gram649_run24_eq)))

def box17503_0_gram649 : Tree 11 := .close 27 0x312032a921a993a8927697a47251a94175a8a98591839543873193a853a887a174a1a37187a571a475a174a154a17451a25151a8a381
private theorem box17503_0_gram649_checked : box17503_0_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram647_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram649_run (by decide +kernel)

def box17503_0_gram647 : Tree 11 := .split 6 0x54a1438151a884a1a9419031 8 10 (-51577403264203) box17503_0_gram648 box17503_0_gram649
private theorem box17503_0_gram647_checked : box17503_0_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram646_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram647_run box17503_0_gram647_left_eq box17503_0_gram647_right_eq box17503_0_gram648_checked box17503_0_gram649_checked

private def box17503_0_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram646_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94154a1938151a891a451a4a371))).map Grid.toRows)
private def box17503_0_gram650_run0 : Option (Grid 11) := box17503_0_gram650_run0Rows.map Grid.ofRows
private theorem box17503_0_gram650_run0_eq : (box17503_0_gram646_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94154a1938151a891a451a4a371)) = box17503_0_gram650_run0 := by decide +kernel

private def box17503_0_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_0_gram650_run8 : Option (Grid 11) := box17503_0_gram650_run8Rows.map Grid.ofRows
private theorem box17503_0_gram650_run8_eq : (box17503_0_gram650_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8)) = box17503_0_gram650_run8 := by decide +kernel

private def box17503_0_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183))).map Grid.toRows)
private def box17503_0_gram650_run16 : Option (Grid 11) := box17503_0_gram650_run16Rows.map Grid.ofRows
private theorem box17503_0_gram650_run16_eq : (box17503_0_gram650_run8.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183)) = box17503_0_gram650_run16 := by decide +kernel

private def box17503_0_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_run16.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a941))).map Grid.toRows)
private def box17503_0_gram650_run24 : Option (Grid 11) := box17503_0_gram650_run24Rows.map Grid.ofRows
private theorem box17503_0_gram650_run24_eq : (box17503_0_gram650_run16.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a941)) = box17503_0_gram650_run24 := by decide +kernel

private def box17503_0_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_0_gram650_run32 : Option (Grid 11) := box17503_0_gram650_run32Rows.map Grid.ofRows
private theorem box17503_0_gram650_run32_eq : (box17503_0_gram650_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_0_gram650_run32 := by decide +kernel

private theorem box17503_0_gram650_run : box17503_0_gram646_right.bind (run row17503Orientation.signs 33 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94154a1938151a891a451a4a371) = box17503_0_gram650_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94154a1938151a891a451a4a371 box17503_0_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a8 box17503_0_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183 box17503_0_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a89183a94193a89183a94193a89183a941 box17503_0_gram650_run24_eq (box17503_0_gram650_run32_eq))))

private def box17503_0_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram650_run32 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram650_left : Option (Grid 11) := box17503_0_gram650_leftRows.map Grid.ofRows
private theorem box17503_0_gram650_left_eq : splitChild? row17503Orientation.signs box17503_0_gram650_run32 0 0 8 10 (-51577403264203) false = box17503_0_gram650_left := by decide +kernel

private def box17503_0_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram650_run32 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram650_right : Option (Grid 11) := box17503_0_gram650_rightRows.map Grid.ofRows
private theorem box17503_0_gram650_right_eq : splitChild? row17503Orientation.signs box17503_0_gram650_run32 0 0 8 10 (-51577403264203) true = box17503_0_gram650_right := by decide +kernel

private def box17503_0_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_left.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a154a143817451a25193a853a851a884a1))).map Grid.toRows)
private def box17503_0_gram651_run0 : Option (Grid 11) := box17503_0_gram651_run0Rows.map Grid.ofRows
private theorem box17503_0_gram651_run0_eq : (box17503_0_gram650_left.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a154a143817451a25193a853a851a884a1)) = box17503_0_gram651_run0 := by decide +kernel

private def box17503_0_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram651_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a1))).map Grid.toRows)
private def box17503_0_gram651_run8 : Option (Grid 11) := box17503_0_gram651_run8Rows.map Grid.ofRows
private theorem box17503_0_gram651_run8_eq : (box17503_0_gram651_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a1)) = box17503_0_gram651_run8 := by decide +kernel

private def box17503_0_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram651_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a985))).map Grid.toRows)
private def box17503_0_gram651_run16 : Option (Grid 11) := box17503_0_gram651_run16Rows.map Grid.ofRows
private theorem box17503_0_gram651_run16_eq : (box17503_0_gram651_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a821977296927697a192a1a3917251a94191a8a985)) = box17503_0_gram651_run16 := by decide +kernel

private def box17503_0_gram651_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram651_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a821977296))).map Grid.toRows)
private def box17503_0_gram651_run24 : Option (Grid 11) := box17503_0_gram651_run24Rows.map Grid.ofRows
private theorem box17503_0_gram651_run24_eq : (box17503_0_gram651_run16.bind (run row17503Orientation.signs 6 0x312032a921a993a821977296)) = box17503_0_gram651_run24 := by decide +kernel

private theorem box17503_0_gram651_run : box17503_0_gram650_left.bind (run row17503Orientation.signs 30 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a154a143817451a25193a853a851a884a1) = box17503_0_gram651_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a154a143817451a25193a853a851a884a1 box17503_0_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a1 box17503_0_gram651_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a821977296927697a192a1a3917251a94191a8a985 box17503_0_gram651_run16_eq (box17503_0_gram651_run24_eq)))

def box17503_0_gram651 : Tree 11 := .close 30 0x312032a921a993a821977296927697a192a1a3917251a94191a8a98591a475a195a8a98575a471a4954374a154a143817451a25193a853a851a884a1
private theorem box17503_0_gram651_checked : box17503_0_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram650_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram651_run (by decide +kernel)

private def box17503_0_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram650_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251a94193a853a851a8918384a1a381a941))).map Grid.toRows)
private def box17503_0_gram652_run0 : Option (Grid 11) := box17503_0_gram652_run0Rows.map Grid.ofRows
private theorem box17503_0_gram652_run0_eq : (box17503_0_gram650_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251a94193a853a851a8918384a1a381a941)) = box17503_0_gram652_run0 := by decide +kernel

private def box17503_0_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram652_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251))).map Grid.toRows)
private def box17503_0_gram652_run8 : Option (Grid 11) := box17503_0_gram652_run8Rows.map Grid.ofRows
private theorem box17503_0_gram652_run8_eq : (box17503_0_gram652_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251)) = box17503_0_gram652_run8 := by decide +kernel

private def box17503_0_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram652_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a4))).map Grid.toRows)
private def box17503_0_gram652_run16 : Option (Grid 11) := box17503_0_gram652_run16Rows.map Grid.ofRows
private theorem box17503_0_gram652_run16_eq : (box17503_0_gram652_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a4)) = box17503_0_gram652_run16 := by decide +kernel

private def box17503_0_gram652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram652_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a491839543))).map Grid.toRows)
private def box17503_0_gram652_run24 : Option (Grid 11) := box17503_0_gram652_run24Rows.map Grid.ofRows
private theorem box17503_0_gram652_run24_eq : (box17503_0_gram652_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a491839543)) = box17503_0_gram652_run24 := by decide +kernel

private def box17503_0_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram652_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a941))).map Grid.toRows)
private def box17503_0_gram652_run32 : Option (Grid 11) := box17503_0_gram652_run32Rows.map Grid.ofRows
private theorem box17503_0_gram652_run32_eq : (box17503_0_gram652_run24.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a941)) = box17503_0_gram652_run32 := by decide +kernel

private def box17503_0_gram652_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram652_run32.bind (run row17503Orientation.signs 7 0x312032a921a993a8a29821977296))).map Grid.toRows)
private def box17503_0_gram652_run40 : Option (Grid 11) := box17503_0_gram652_run40Rows.map Grid.ofRows
private theorem box17503_0_gram652_run40_eq : (box17503_0_gram652_run32.bind (run row17503Orientation.signs 7 0x312032a921a993a8a29821977296)) = box17503_0_gram652_run40 := by decide +kernel

private theorem box17503_0_gram652_run : box17503_0_gram650_right.bind (run row17503Orientation.signs 47 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251a94193a853a851a8918384a1a381a941) = box17503_0_gram652_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251a94193a853a851a8918384a1a381a941 box17503_0_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251 box17503_0_gram652_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a4 box17503_0_gram652_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a491839543 box17503_0_gram652_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a941 box17503_0_gram652_run32_eq (box17503_0_gram652_run40_eq)))))

def box17503_0_gram652 : Tree 11 := .close 47 0x312032a921a993a8a2982197729692768295a98597a192a1a3917251a94195a89276a98597a491a471a49183954375a174a17251a94193a882a5a98571a49183954375a174a154a143817451a251a94193a853a851a8918384a1a381a941
private theorem box17503_0_gram652_checked : box17503_0_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram650_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram652_run (by decide +kernel)

def box17503_0_gram650 : Tree 11 := .split 33 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a89183a94154a1938151a891a451a4a371 8 10 (-51577403264203) box17503_0_gram651 box17503_0_gram652
private theorem box17503_0_gram650_checked : box17503_0_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram646_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram650_run box17503_0_gram650_left_eq box17503_0_gram650_right_eq box17503_0_gram651_checked box17503_0_gram652_checked

def box17503_0_gram646 : Tree 11 := .split 13 0x9183938191839381918393819183938191839381918384318031 1 10 (129615691845372) box17503_0_gram647 box17503_0_gram650
private theorem box17503_0_gram646_checked : box17503_0_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram646_run box17503_0_gram646_left_eq box17503_0_gram646_right_eq box17503_0_gram647_checked box17503_0_gram650_checked

def box17503_0_gram638 : Tree 11 := .split 0 0x0 1 8 (169508286910362) box17503_0_gram639 box17503_0_gram646
private theorem box17503_0_gram638_checked : box17503_0_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram622_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram638_run box17503_0_gram638_left_eq box17503_0_gram638_right_eq box17503_0_gram639_checked box17503_0_gram646_checked

def box17503_0_gram622 : Tree 11 := .split 2 0x91a451a4 8 10 (-64583784694398) box17503_0_gram623 box17503_0_gram638
theorem box17503_0_gram622_checked : box17503_0_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram604_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram622_run box17503_0_gram622_left_eq box17503_0_gram622_right_eq box17503_0_gram623_checked box17503_0_gram638_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
