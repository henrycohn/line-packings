module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram972_run : box17503_11_gram958_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram958_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram958_right

private def box17503_11_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram958_right 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram972_left : Option (Grid 11) := box17503_11_gram972_leftRows.map Grid.ofRows
private theorem box17503_11_gram972_left_eq : splitChild? row17503Orientation.signs box17503_11_gram958_right 0 0 1 10 (112041907122222) false = box17503_11_gram972_left := by decide +kernel

private def box17503_11_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram958_right 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram972_right : Option (Grid 11) := box17503_11_gram972_rightRows.map Grid.ofRows
private theorem box17503_11_gram972_right_eq : splitChild? row17503Orientation.signs box17503_11_gram958_right 0 0 1 10 (112041907122222) true = box17503_11_gram972_right := by decide +kernel

private def box17503_11_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram972_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_11_gram973_run0 : Option (Grid 11) := box17503_11_gram973_run0Rows.map Grid.ofRows
private theorem box17503_11_gram973_run0_eq : (box17503_11_gram972_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_11_gram973_run0 := by decide +kernel

private theorem box17503_11_gram973_run : box17503_11_gram972_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_11_gram973_run0 :=
  box17503_11_gram973_run0_eq

private def box17503_11_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram973_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram973_left : Option (Grid 11) := box17503_11_gram973_leftRows.map Grid.ofRows
private theorem box17503_11_gram973_left_eq : splitChild? row17503Orientation.signs box17503_11_gram973_run0 0 0 1 8 (163049309957412) false = box17503_11_gram973_left := by decide +kernel

private def box17503_11_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram973_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram973_right : Option (Grid 11) := box17503_11_gram973_rightRows.map Grid.ofRows
private theorem box17503_11_gram973_right_eq : splitChild? row17503Orientation.signs box17503_11_gram973_run0 0 0 1 8 (163049309957412) true = box17503_11_gram973_right := by decide +kernel

private def box17503_11_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram973_left.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a850a8918484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram974_run0 : Option (Grid 11) := box17503_11_gram974_run0Rows.map Grid.ofRows
private theorem box17503_11_gram974_run0_eq : (box17503_11_gram973_left.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a850a8918484a140a1a3819381a0818031)) = box17503_11_gram974_run0 := by decide +kernel

private def box17503_11_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram974_run0.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a8))).map Grid.toRows)
private def box17503_11_gram974_run8 : Option (Grid 11) := box17503_11_gram974_run8Rows.map Grid.ofRows
private theorem box17503_11_gram974_run8_eq : (box17503_11_gram974_run0.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a8)) = box17503_11_gram974_run8 := by decide +kernel

private def box17503_11_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram974_run8.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a1))).map Grid.toRows)
private def box17503_11_gram974_run16 : Option (Grid 11) := box17503_11_gram974_run16Rows.map Grid.ofRows
private theorem box17503_11_gram974_run16_eq : (box17503_11_gram974_run8.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a1)) = box17503_11_gram974_run16 := by decide +kernel

private def box17503_11_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram974_run16.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251))).map Grid.toRows)
private def box17503_11_gram974_run24 : Option (Grid 11) := box17503_11_gram974_run24Rows.map Grid.ofRows
private theorem box17503_11_gram974_run24_eq : (box17503_11_gram974_run16.bind (run row17503Orientation.signs 8 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251)) = box17503_11_gram974_run24 := by decide +kernel

private def box17503_11_gram974_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram974_run24.bind (run row17503Orientation.signs 7 0x943292a142a121a0a920321021a9))).map Grid.toRows)
private def box17503_11_gram974_run32 : Option (Grid 11) := box17503_11_gram974_run32Rows.map Grid.ofRows
private theorem box17503_11_gram974_run32_eq : (box17503_11_gram974_run24.bind (run row17503Orientation.signs 7 0x943292a142a121a0a920321021a9)) = box17503_11_gram974_run32 := by decide +kernel

private theorem box17503_11_gram974_run : box17503_11_gram973_left.bind (run row17503Orientation.signs 39 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a850a8918484a140a1a3819381a0818031) = box17503_11_gram974_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a850a8918484a140a1a3819381a0818031 box17503_11_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a8 box17503_11_gram974_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a1 box17503_11_gram974_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251 box17503_11_gram974_run24_eq (box17503_11_gram974_run32_eq))))

def box17503_11_gram974 : Tree 11 := .close 39 0x943292a142a121a0a920321021a9429821a772969276a285928597a17251425182a021a0a98090849543904375a154a193814381a2519031215053a851a850a8918484a140a1a3819381a0818031
private theorem box17503_11_gram974_checked : box17503_11_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram973_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram974_run (by decide +kernel)

private def box17503_11_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram973_right.bind (run row17503Orientation.signs 8 0xa251425121a075a154a193814381a251a94191a851a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram975_run0 : Option (Grid 11) := box17503_11_gram975_run0Rows.map Grid.ofRows
private theorem box17503_11_gram975_run0_eq : (box17503_11_gram973_right.bind (run row17503Orientation.signs 8 0xa251425121a075a154a193814381a251a94191a851a887a384a1a381a0818031)) = box17503_11_gram975_run0 := by decide +kernel

private def box17503_11_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram975_run0.bind (run row17503Orientation.signs 8 0xa251425121a075a154a193814381a251))).map Grid.toRows)
private def box17503_11_gram975_run8 : Option (Grid 11) := box17503_11_gram975_run8Rows.map Grid.ofRows
private theorem box17503_11_gram975_run8_eq : (box17503_11_gram975_run0.bind (run row17503Orientation.signs 8 0xa251425121a075a154a193814381a251)) = box17503_11_gram975_run8 := by decide +kernel

private theorem box17503_11_gram975_run : box17503_11_gram973_right.bind (run row17503Orientation.signs 16 0xa251425121a075a154a193814381a251a94191a851a887a384a1a381a0818031) = box17503_11_gram975_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251425121a075a154a193814381a251a94191a851a887a384a1a381a0818031 box17503_11_gram975_run0_eq (box17503_11_gram975_run8_eq)

private def box17503_11_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram975_run8 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram975_left : Option (Grid 11) := box17503_11_gram975_leftRows.map Grid.ofRows
private theorem box17503_11_gram975_left_eq : splitChild? row17503Orientation.signs box17503_11_gram975_run8 0 0 8 10 (-105803749436503) false = box17503_11_gram975_left := by decide +kernel

private def box17503_11_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram975_run8 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram975_right : Option (Grid 11) := box17503_11_gram975_rightRows.map Grid.ofRows
private theorem box17503_11_gram975_right_eq : splitChild? row17503Orientation.signs box17503_11_gram975_run8 0 0 8 10 (-105803749436503) true = box17503_11_gram975_right := by decide +kernel

private def box17503_11_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram975_left.bind (run row17503Orientation.signs 8 0x6120321021a0a285605275a182a053a891a851a850a882a5918484a1a081))).map Grid.toRows)
private def box17503_11_gram976_run0 : Option (Grid 11) := box17503_11_gram976_run0Rows.map Grid.ofRows
private theorem box17503_11_gram976_run0_eq : (box17503_11_gram975_left.bind (run row17503Orientation.signs 8 0x6120321021a0a285605275a182a053a891a851a850a882a5918484a1a081)) = box17503_11_gram976_run0 := by decide +kernel

private def box17503_11_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram976_run0.bind (run row17503Orientation.signs 7 0x6120321021a0a285605275a182a0))).map Grid.toRows)
private def box17503_11_gram976_run8 : Option (Grid 11) := box17503_11_gram976_run8Rows.map Grid.ofRows
private theorem box17503_11_gram976_run8_eq : (box17503_11_gram976_run0.bind (run row17503Orientation.signs 7 0x6120321021a0a285605275a182a0)) = box17503_11_gram976_run8 := by decide +kernel

private theorem box17503_11_gram976_run : box17503_11_gram975_left.bind (run row17503Orientation.signs 15 0x6120321021a0a285605275a182a053a891a851a850a882a5918484a1a081) = box17503_11_gram976_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x6120321021a0a285605275a182a053a891a851a850a882a5918484a1a081 box17503_11_gram976_run0_eq (box17503_11_gram976_run8_eq)

private def box17503_11_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram976_run8 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram976_left : Option (Grid 11) := box17503_11_gram976_leftRows.map Grid.ofRows
private theorem box17503_11_gram976_left_eq : splitChild? row17503Orientation.signs box17503_11_gram976_run8 0 0 1 10 (105803749436502) false = box17503_11_gram976_left := by decide +kernel

private def box17503_11_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram976_run8 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram976_right : Option (Grid 11) := box17503_11_gram976_rightRows.map Grid.ofRows
private theorem box17503_11_gram976_right_eq : splitChild? row17503Orientation.signs box17503_11_gram976_run8 0 0 1 10 (105803749436502) true = box17503_11_gram976_right := by decide +kernel

private def box17503_11_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram976_left.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a184a192a142a1a2517251a94121a0))).map Grid.toRows)
private def box17503_11_gram977_run0 : Option (Grid 11) := box17503_11_gram977_run0Rows.map Grid.ofRows
private theorem box17503_11_gram977_run0_eq : (box17503_11_gram976_left.bind (run row17503Orientation.signs 8 0x429882a77296927697a187a184a192a142a1a2517251a94121a0)) = box17503_11_gram977_run0 := by decide +kernel

private def box17503_11_gram977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram977_run0.bind (run row17503Orientation.signs 5 0x429882a77296927697a1))).map Grid.toRows)
private def box17503_11_gram977_run8 : Option (Grid 11) := box17503_11_gram977_run8Rows.map Grid.ofRows
private theorem box17503_11_gram977_run8_eq : (box17503_11_gram977_run0.bind (run row17503Orientation.signs 5 0x429882a77296927697a1)) = box17503_11_gram977_run8 := by decide +kernel

private theorem box17503_11_gram977_run : box17503_11_gram976_left.bind (run row17503Orientation.signs 13 0x429882a77296927697a187a184a192a142a1a2517251a94121a0) = box17503_11_gram977_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x429882a77296927697a187a184a192a142a1a2517251a94121a0 box17503_11_gram977_run0_eq (box17503_11_gram977_run8_eq)

def box17503_11_gram977 : Tree 11 := .close 13 0x429882a77296927697a187a184a192a142a1a2517251a94121a0
private theorem box17503_11_gram977_checked : box17503_11_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram976_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram977_run (by decide +kernel)

private def box17503_11_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram976_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a8729691847183954387a184a192a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram978_run0 : Option (Grid 11) := box17503_11_gram978_run0Rows.map Grid.ofRows
private theorem box17503_11_gram978_run0_eq : (box17503_11_gram976_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a8729691847183954387a184a192a1a381a081a941)) = box17503_11_gram978_run0 := by decide +kernel

private def box17503_11_gram978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram978_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a872969184))).map Grid.toRows)
private def box17503_11_gram978_run8 : Option (Grid 11) := box17503_11_gram978_run8Rows.map Grid.ofRows
private theorem box17503_11_gram978_run8_eq : (box17503_11_gram978_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a872969184)) = box17503_11_gram978_run8 := by decide +kernel

private def box17503_11_gram978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram978_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a2517251))).map Grid.toRows)
private def box17503_11_gram978_run16 : Option (Grid 11) := box17503_11_gram978_run16Rows.map Grid.ofRows
private theorem box17503_11_gram978_run16_eq : (box17503_11_gram978_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637254a192a14381a2517251)) = box17503_11_gram978_run16 := by decide +kernel

private def box17503_11_gram978_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram978_run16.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_11_gram978_run24 : Option (Grid 11) := box17503_11_gram978_run24Rows.map Grid.ofRows
private theorem box17503_11_gram978_run24_eq : (box17503_11_gram978_run16.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_11_gram978_run24 := by decide +kernel

private theorem box17503_11_gram978_run : box17503_11_gram976_right.bind (run row17503Orientation.signs 27 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a8729691847183954387a184a192a1a381a081a941) = box17503_11_gram978_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a8729691847183954387a184a192a1a381a081a941 box17503_11_gram978_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a872969184 box17503_11_gram978_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194645391a26592637254a192a14381a2517251 box17503_11_gram978_run16_eq (box17503_11_gram978_run24_eq)))

def box17503_11_gram978 : Tree 11 := .close 27 0x21766194645391a26592637254a192a14381a25172513251a94121a053a891a851a8729691847183954387a184a192a1a381a081a941
private theorem box17503_11_gram978_checked : box17503_11_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram976_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram978_run (by decide +kernel)

def box17503_11_gram976 : Tree 11 := .split 15 0x6120321021a0a285605275a182a053a891a851a850a882a5918484a1a081 1 10 (105803749436502) box17503_11_gram977 box17503_11_gram978
private theorem box17503_11_gram976_checked : box17503_11_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram975_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram976_run box17503_11_gram976_left_eq box17503_11_gram976_right_eq box17503_11_gram977_checked box17503_11_gram978_checked

private def box17503_11_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram975_right.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8a2859184a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram979_run0 : Option (Grid 11) := box17503_11_gram979_run0Rows.map Grid.ofRows
private theorem box17503_11_gram979_run0_eq : (box17503_11_gram975_right.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8a2859184a94387a184a1a381a08182a0)) = box17503_11_gram979_run0 := by decide +kernel

private def box17503_11_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram979_run0.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8))).map Grid.toRows)
private def box17503_11_gram979_run8 : Option (Grid 11) := box17503_11_gram979_run8Rows.map Grid.ofRows
private theorem box17503_11_gram979_run8_eq : (box17503_11_gram979_run0.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8)) = box17503_11_gram979_run8 := by decide +kernel

private def box17503_11_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram979_run8.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a19381))).map Grid.toRows)
private def box17503_11_gram979_run16 : Option (Grid 11) := box17503_11_gram979_run16Rows.map Grid.ofRows
private theorem box17503_11_gram979_run16_eq : (box17503_11_gram979_run8.bind (run row17503Orientation.signs 8 0xa5415421512021a9429882a721a772969276a285a94397a154a192a19381)) = box17503_11_gram979_run16 := by decide +kernel

private def box17503_11_gram979_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram979_run16.bind (run row17503Orientation.signs 7 0xa5415421512021a9429882a721a7))).map Grid.toRows)
private def box17503_11_gram979_run24 : Option (Grid 11) := box17503_11_gram979_run24Rows.map Grid.ofRows
private theorem box17503_11_gram979_run24_eq : (box17503_11_gram979_run16.bind (run row17503Orientation.signs 7 0xa5415421512021a9429882a721a7)) = box17503_11_gram979_run24 := by decide +kernel

private theorem box17503_11_gram979_run : box17503_11_gram975_right.bind (run row17503Orientation.signs 31 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8a2859184a94387a184a1a381a08182a0) = box17503_11_gram979_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8a2859184a94387a184a1a381a08182a0 box17503_11_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8 box17503_11_gram979_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa5415421512021a9429882a721a772969276a285a94397a154a192a19381 box17503_11_gram979_run16_eq (box17503_11_gram979_run24_eq)))

def box17503_11_gram979 : Tree 11 := .close 31 0xa5415421512021a9429882a721a772969276a285a94397a154a192a193814381a251725182a021a091a851a850a8a2859184a94387a184a1a381a08182a0
private theorem box17503_11_gram979_checked : box17503_11_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram975_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram979_run (by decide +kernel)

def box17503_11_gram975 : Tree 11 := .split 16 0xa251425121a075a154a193814381a251a94191a851a887a384a1a381a0818031 8 10 (-105803749436503) box17503_11_gram976 box17503_11_gram979
private theorem box17503_11_gram975_checked : box17503_11_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram973_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram975_run box17503_11_gram975_left_eq box17503_11_gram975_right_eq box17503_11_gram976_checked box17503_11_gram979_checked

def box17503_11_gram973 : Tree 11 := .split 2 0xa031a381 1 8 (163049309957412) box17503_11_gram974 box17503_11_gram975
private theorem box17503_11_gram973_checked : box17503_11_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram972_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram973_run box17503_11_gram973_left_eq box17503_11_gram973_right_eq box17503_11_gram974_checked box17503_11_gram975_checked

private def box17503_11_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram972_right.bind (run row17503Orientation.signs 4 0xa94191a891a451a4))).map Grid.toRows)
private def box17503_11_gram980_run0 : Option (Grid 11) := box17503_11_gram980_run0Rows.map Grid.ofRows
private theorem box17503_11_gram980_run0_eq : (box17503_11_gram972_right.bind (run row17503Orientation.signs 4 0xa94191a891a451a4)) = box17503_11_gram980_run0 := by decide +kernel

private theorem box17503_11_gram980_run : box17503_11_gram972_right.bind (run row17503Orientation.signs 4 0xa94191a891a451a4) = box17503_11_gram980_run0 :=
  box17503_11_gram980_run0_eq

private def box17503_11_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram980_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram980_left : Option (Grid 11) := box17503_11_gram980_leftRows.map Grid.ofRows
private theorem box17503_11_gram980_left_eq : splitChild? row17503Orientation.signs box17503_11_gram980_run0 0 0 1 8 (163049309957412) false = box17503_11_gram980_left := by decide +kernel

private def box17503_11_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram980_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram980_right : Option (Grid 11) := box17503_11_gram980_rightRows.map Grid.ofRows
private theorem box17503_11_gram980_right_eq : splitChild? row17503Orientation.signs box17503_11_gram980_run0 0 0 1 8 (163049309957412) true = box17503_11_gram980_right := by decide +kernel

private def box17503_11_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram980_left.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a25153a851a8a083908384a1a38193818031))).map Grid.toRows)
private def box17503_11_gram981_run0 : Option (Grid 11) := box17503_11_gram981_run0Rows.map Grid.ofRows
private theorem box17503_11_gram981_run0_eq : (box17503_11_gram980_left.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a25153a851a8a083908384a1a38193818031)) = box17503_11_gram981_run0 := by decide +kernel

private def box17503_11_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a251))).map Grid.toRows)
private def box17503_11_gram981_run8 : Option (Grid 11) := box17503_11_gram981_run8Rows.map Grid.ofRows
private theorem box17503_11_gram981_run8_eq : (box17503_11_gram981_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a251)) = box17503_11_gram981_run8 := by decide +kernel

private def box17503_11_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084))).map Grid.toRows)
private def box17503_11_gram981_run16 : Option (Grid 11) := box17503_11_gram981_run16Rows.map Grid.ofRows
private theorem box17503_11_gram981_run16_eq : (box17503_11_gram981_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084)) = box17503_11_gram981_run16 := by decide +kernel

private def box17503_11_gram981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_run16.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1))).map Grid.toRows)
private def box17503_11_gram981_run24 : Option (Grid 11) := box17503_11_gram981_run24Rows.map Grid.ofRows
private theorem box17503_11_gram981_run24_eq : (box17503_11_gram981_run16.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1)) = box17503_11_gram981_run24 := by decide +kernel

private def box17503_11_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_run24.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1))).map Grid.toRows)
private def box17503_11_gram981_run32 : Option (Grid 11) := box17503_11_gram981_run32Rows.map Grid.ofRows
private theorem box17503_11_gram981_run32_eq : (box17503_11_gram981_run24.bind (run row17503Orientation.signs 8 0x905292a1a9419180905292a1a9419180905292a1)) = box17503_11_gram981_run32 := by decide +kernel

private def box17503_11_gram981_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_run32.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_11_gram981_run40 : Option (Grid 11) := box17503_11_gram981_run40Rows.map Grid.ofRows
private theorem box17503_11_gram981_run40_eq : (box17503_11_gram981_run32.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_11_gram981_run40 := by decide +kernel

private theorem box17503_11_gram981_run : box17503_11_gram980_left.bind (run row17503Orientation.signs 42 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a25153a851a8a083908384a1a38193818031) = box17503_11_gram981_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a25153a851a8a083908384a1a38193818031 box17503_11_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a251 box17503_11_gram981_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084 box17503_11_gram981_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1 box17503_11_gram981_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a9419180905292a1a9419180905292a1 box17503_11_gram981_run32_eq (box17503_11_gram981_run40_eq)))))

private def box17503_11_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram981_run40 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram981_left : Option (Grid 11) := box17503_11_gram981_leftRows.map Grid.ofRows
private theorem box17503_11_gram981_left_eq : splitChild? row17503Orientation.signs box17503_11_gram981_run40 0 0 8 10 (-105803749436503) false = box17503_11_gram981_left := by decide +kernel

private def box17503_11_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram981_run40 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram981_right : Option (Grid 11) := box17503_11_gram981_rightRows.map Grid.ofRows
private theorem box17503_11_gram981_right_eq : splitChild? row17503Orientation.signs box17503_11_gram981_run40 0 0 8 10 (-105803749436503) true = box17503_11_gram981_right := by decide +kernel

private def box17503_11_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_left.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809140409890a292a1a285))).map Grid.toRows)
private def box17503_11_gram982_run0 : Option (Grid 11) := box17503_11_gram982_run0Rows.map Grid.ofRows
private theorem box17503_11_gram982_run0_eq : (box17503_11_gram981_left.bind (run row17503Orientation.signs 8 0x908490a2a941a0418490a9809140409890a292a1a285)) = box17503_11_gram982_run0 := by decide +kernel

private def box17503_11_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram982_run0.bind (run row17503Orientation.signs 3 0x908490a2a941))).map Grid.toRows)
private def box17503_11_gram982_run8 : Option (Grid 11) := box17503_11_gram982_run8Rows.map Grid.ofRows
private theorem box17503_11_gram982_run8_eq : (box17503_11_gram982_run0.bind (run row17503Orientation.signs 3 0x908490a2a941)) = box17503_11_gram982_run8 := by decide +kernel

private theorem box17503_11_gram982_run : box17503_11_gram981_left.bind (run row17503Orientation.signs 11 0x908490a2a941a0418490a9809140409890a292a1a285) = box17503_11_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x908490a2a941a0418490a9809140409890a292a1a285 box17503_11_gram982_run0_eq (box17503_11_gram982_run8_eq)

def box17503_11_gram982 : Tree 11 := .close 11 0x908490a2a941a0418490a9809140409890a292a1a285
private theorem box17503_11_gram982_checked : box17503_11_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram981_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram982_run (by decide +kernel)

private def box17503_11_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram981_right.bind (run row17503Orientation.signs 8 0x4098809490a284a140a1a081a9419180))).map Grid.toRows)
private def box17503_11_gram983_run0 : Option (Grid 11) := box17503_11_gram983_run0Rows.map Grid.ofRows
private theorem box17503_11_gram983_run0_eq : (box17503_11_gram981_right.bind (run row17503Orientation.signs 8 0x4098809490a284a140a1a081a9419180)) = box17503_11_gram983_run0 := by decide +kernel

private theorem box17503_11_gram983_run : box17503_11_gram981_right.bind (run row17503Orientation.signs 8 0x4098809490a284a140a1a081a9419180) = box17503_11_gram983_run0 :=
  box17503_11_gram983_run0_eq

def box17503_11_gram983 : Tree 11 := .close 8 0x4098809490a284a140a1a081a9419180
private theorem box17503_11_gram983_checked : box17503_11_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram981_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram983_run (by decide +kernel)

def box17503_11_gram981 : Tree 11 := .split 42 0x905292a1a9419180905292a1a9419180905292a1a9419180905292a1a9419180905292a1908191a221a0a28582a0a28582a09084a9439543504354a14381a0814081a25153a851a8a083908384a1a38193818031 8 10 (-105803749436503) box17503_11_gram982 box17503_11_gram983
private theorem box17503_11_gram981_checked : box17503_11_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram980_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram981_run box17503_11_gram981_left_eq box17503_11_gram981_right_eq box17503_11_gram982_checked box17503_11_gram983_checked

private def box17503_11_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram980_right.bind (run row17503Orientation.signs 8 0x908190a1a941a031903191a8a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram984_run0 : Option (Grid 11) := box17503_11_gram984_run0Rows.map Grid.ofRows
private theorem box17503_11_gram984_run0_eq : (box17503_11_gram980_right.bind (run row17503Orientation.signs 8 0x908190a1a941a031903191a8a3819381a0818031)) = box17503_11_gram984_run0 := by decide +kernel

private def box17503_11_gram984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram984_run0.bind (run row17503Orientation.signs 2 0x908190a1))).map Grid.toRows)
private def box17503_11_gram984_run8 : Option (Grid 11) := box17503_11_gram984_run8Rows.map Grid.ofRows
private theorem box17503_11_gram984_run8_eq : (box17503_11_gram984_run0.bind (run row17503Orientation.signs 2 0x908190a1)) = box17503_11_gram984_run8 := by decide +kernel

private theorem box17503_11_gram984_run : box17503_11_gram980_right.bind (run row17503Orientation.signs 10 0x908190a1a941a031903191a8a3819381a0818031) = box17503_11_gram984_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908190a1a941a031903191a8a3819381a0818031 box17503_11_gram984_run0_eq (box17503_11_gram984_run8_eq)

private def box17503_11_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram984_run8 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram984_left : Option (Grid 11) := box17503_11_gram984_leftRows.map Grid.ofRows
private theorem box17503_11_gram984_left_eq : splitChild? row17503Orientation.signs box17503_11_gram984_run8 0 0 8 10 (-105803749436503) false = box17503_11_gram984_left := by decide +kernel

private def box17503_11_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram984_run8 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram984_right : Option (Grid 11) := box17503_11_gram984_rightRows.map Grid.ofRows
private theorem box17503_11_gram984_right_eq : splitChild? row17503Orientation.signs box17503_11_gram984_run8 0 0 8 10 (-105803749436503) true = box17503_11_gram984_right := by decide +kernel

private def box17503_11_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram984_left.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_11_gram985_run0 : Option (Grid 11) := box17503_11_gram985_run0Rows.map Grid.ofRows
private theorem box17503_11_gram985_run0_eq : (box17503_11_gram984_left.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_11_gram985_run0 := by decide +kernel

private theorem box17503_11_gram985_run : box17503_11_gram984_left.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_11_gram985_run0 :=
  box17503_11_gram985_run0_eq

private def box17503_11_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram985_run0 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram985_left : Option (Grid 11) := box17503_11_gram985_leftRows.map Grid.ofRows
private theorem box17503_11_gram985_left_eq : splitChild? row17503Orientation.signs box17503_11_gram985_run0 0 0 1 10 (118280064807941) false = box17503_11_gram985_left := by decide +kernel

private def box17503_11_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram985_run0 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram985_right : Option (Grid 11) := box17503_11_gram985_rightRows.map Grid.ofRows
private theorem box17503_11_gram985_right_eq : splitChild? row17503Orientation.signs box17503_11_gram985_run0 0 0 1 10 (118280064807941) true = box17503_11_gram985_right := by decide +kernel

private def box17503_11_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram985_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a850a8718387a184a1a381a081a251a941))).map Grid.toRows)
private def box17503_11_gram986_run0 : Option (Grid 11) := box17503_11_gram986_run0Rows.map Grid.ofRows
private theorem box17503_11_gram986_run0_eq : (box17503_11_gram985_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a850a8718387a184a1a381a081a251a941)) = box17503_11_gram986_run0 := by decide +kernel

private def box17503_11_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram986_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a8))).map Grid.toRows)
private def box17503_11_gram986_run8 : Option (Grid 11) := box17503_11_gram986_run8Rows.map Grid.ofRows
private theorem box17503_11_gram986_run8_eq : (box17503_11_gram986_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a8)) = box17503_11_gram986_run8 := by decide +kernel

private def box17503_11_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram986_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a1))).map Grid.toRows)
private def box17503_11_gram986_run16 : Option (Grid 11) := box17503_11_gram986_run16Rows.map Grid.ofRows
private theorem box17503_11_gram986_run16_eq : (box17503_11_gram986_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a1)) = box17503_11_gram986_run16 := by decide +kernel

private def box17503_11_gram986_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram986_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251))).map Grid.toRows)
private def box17503_11_gram986_run24 : Option (Grid 11) := box17503_11_gram986_run24Rows.map Grid.ofRows
private theorem box17503_11_gram986_run24_eq : (box17503_11_gram986_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a25172513251)) = box17503_11_gram986_run24 := by decide +kernel

private def box17503_11_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram986_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_11_gram986_run32 : Option (Grid 11) := box17503_11_gram986_run32Rows.map Grid.ofRows
private theorem box17503_11_gram986_run32_eq : (box17503_11_gram986_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_11_gram986_run32 := by decide +kernel

private theorem box17503_11_gram986_run : box17503_11_gram985_left.bind (run row17503Orientation.signs 34 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a850a8718387a184a1a381a081a251a941) = box17503_11_gram986_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a850a8718387a184a1a381a081a251a941 box17503_11_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a8 box17503_11_gram986_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a1 box17503_11_gram986_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21766194645391a26592637292a1a25172513251 box17503_11_gram986_run24_eq (box17503_11_gram986_run32_eq))))

def box17503_11_gram986 : Tree 11 := .close 34 0x21766194645391a26592637292a1a2517251325121306120321072969543605297a175a154a192a14381a251325121a053a851a850a8718387a184a1a381a081a251a941
private theorem box17503_11_gram986_checked : box17503_11_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram985_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram986_run (by decide +kernel)

private def box17503_11_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram985_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a891a851a891a4718387a154a1a381a081))).map Grid.toRows)
private def box17503_11_gram987_run0 : Option (Grid 11) := box17503_11_gram987_run0Rows.map Grid.ofRows
private theorem box17503_11_gram987_run0_eq : (box17503_11_gram985_right.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a891a851a891a4718387a154a1a381a081)) = box17503_11_gram987_run0 := by decide +kernel

private def box17503_11_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram987_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a8))).map Grid.toRows)
private def box17503_11_gram987_run8 : Option (Grid 11) := box17503_11_gram987_run8Rows.map Grid.ofRows
private theorem box17503_11_gram987_run8_eq : (box17503_11_gram987_run0.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a8)) = box17503_11_gram987_run8 := by decide +kernel

private def box17503_11_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram987_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a1))).map Grid.toRows)
private def box17503_11_gram987_run16 : Option (Grid 11) := box17503_11_gram987_run16Rows.map Grid.ofRows
private theorem box17503_11_gram987_run16_eq : (box17503_11_gram987_run8.bind (run row17503Orientation.signs 8 0x21766194645365926372615292a1a25172513251213032107296954397a1)) = box17503_11_gram987_run16 := by decide +kernel

private def box17503_11_gram987_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram987_run16.bind (run row17503Orientation.signs 7 0x21766194645365926372615292a1))).map Grid.toRows)
private def box17503_11_gram987_run24 : Option (Grid 11) := box17503_11_gram987_run24Rows.map Grid.ofRows
private theorem box17503_11_gram987_run24_eq : (box17503_11_gram987_run16.bind (run row17503Orientation.signs 7 0x21766194645365926372615292a1)) = box17503_11_gram987_run24 := by decide +kernel

private theorem box17503_11_gram987_run : box17503_11_gram985_right.bind (run row17503Orientation.signs 31 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a891a851a891a4718387a154a1a381a081) = box17503_11_gram987_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a891a851a891a4718387a154a1a381a081 box17503_11_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a8 box17503_11_gram987_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645365926372615292a1a25172513251213032107296954397a1 box17503_11_gram987_run16_eq (box17503_11_gram987_run24_eq)))

def box17503_11_gram987 : Tree 11 := .close 31 0x21766194645365926372615292a1a25172513251213032107296954397a175a192a14351a2513251a94121a053a891a851a891a4718387a154a1a381a081
private theorem box17503_11_gram987_checked : box17503_11_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram985_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram987_run (by decide +kernel)

def box17503_11_gram985 : Tree 11 := .split 2 0xa25151a8 1 10 (118280064807941) box17503_11_gram986 box17503_11_gram987
private theorem box17503_11_gram985_checked : box17503_11_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram984_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram985_run box17503_11_gram985_left_eq box17503_11_gram985_right_eq box17503_11_gram986_checked box17503_11_gram987_checked

private def box17503_11_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram984_right.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251215053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_11_gram988_run0 : Option (Grid 11) := box17503_11_gram988_run0Rows.map Grid.ofRows
private theorem box17503_11_gram988_run0_eq : (box17503_11_gram984_right.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251215053a891a851a850a884a1a381a081)) = box17503_11_gram988_run0 := by decide +kernel

private def box17503_11_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run0.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251))).map Grid.toRows)
private def box17503_11_gram988_run8 : Option (Grid 11) := box17503_11_gram988_run8Rows.map Grid.ofRows
private theorem box17503_11_gram988_run8_eq : (box17503_11_gram988_run0.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251)) = box17503_11_gram988_run8 := by decide +kernel

private def box17503_11_gram988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run8.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a0))).map Grid.toRows)
private def box17503_11_gram988_run16 : Option (Grid 11) := box17503_11_gram988_run16Rows.map Grid.ofRows
private theorem box17503_11_gram988_run16_eq : (box17503_11_gram988_run8.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a0)) = box17503_11_gram988_run16 := by decide +kernel

private def box17503_11_gram988_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run16.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130))).map Grid.toRows)
private def box17503_11_gram988_run24 : Option (Grid 11) := box17503_11_gram988_run24Rows.map Grid.ofRows
private theorem box17503_11_gram988_run24_eq : (box17503_11_gram988_run16.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130)) = box17503_11_gram988_run24 := by decide +kernel

private def box17503_11_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run24.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a2853251823121303210))).map Grid.toRows)
private def box17503_11_gram988_run32 : Option (Grid 11) := box17503_11_gram988_run32Rows.map Grid.ofRows
private theorem box17503_11_gram988_run32_eq : (box17503_11_gram988_run24.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a2853251823121303210)) = box17503_11_gram988_run32 := by decide +kernel

private def box17503_11_gram988_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run32.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231))).map Grid.toRows)
private def box17503_11_gram988_run40 : Option (Grid 11) := box17503_11_gram988_run40Rows.map Grid.ofRows
private theorem box17503_11_gram988_run40_eq : (box17503_11_gram988_run32.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130321021303210a285905292a132518231)) = box17503_11_gram988_run40 := by decide +kernel

private def box17503_11_gram988_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_run40.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130))).map Grid.toRows)
private def box17503_11_gram988_run48 : Option (Grid 11) := box17503_11_gram988_run48Rows.map Grid.ofRows
private theorem box17503_11_gram988_run48_eq : (box17503_11_gram988_run40.bind (run row17503Orientation.signs 8 0xa285905292a132518231502191802130)) = box17503_11_gram988_run48 := by decide +kernel

private theorem box17503_11_gram988_run : box17503_11_gram984_right.bind (run row17503Orientation.signs 56 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251215053a891a851a850a884a1a381a081) = box17503_11_gram988_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251215053a891a851a850a884a1a381a081 box17503_11_gram988_run0_eq (run_from_eq row17503Orientation.signs 8 40 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251 box17503_11_gram988_run8_eq (run_from_eq row17503Orientation.signs 8 32 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a0 box17503_11_gram988_run16_eq (run_from_eq row17503Orientation.signs 8 24 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130 box17503_11_gram988_run24_eq (run_from_eq row17503Orientation.signs 8 16 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a2853251823121303210 box17503_11_gram988_run32_eq (run_from_eq row17503Orientation.signs 8 8 0xa285905292a132518231502191802130321021303210a285905292a132518231 box17503_11_gram988_run40_eq (box17503_11_gram988_run48_eq))))))

private def box17503_11_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram988_run48 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram988_left : Option (Grid 11) := box17503_11_gram988_leftRows.map Grid.ofRows
private theorem box17503_11_gram988_left_eq : splitChild? row17503Orientation.signs box17503_11_gram988_run48 0 0 1 10 (118280064807941) false = box17503_11_gram988_left := by decide +kernel

private def box17503_11_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram988_run48 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram988_right : Option (Grid 11) := box17503_11_gram988_rightRows.map Grid.ofRows
private theorem box17503_11_gram988_right_eq : splitChild? row17503Orientation.signs box17503_11_gram988_run48 0 0 1 10 (118280064807941) true = box17503_11_gram988_right := by decide +kernel

private def box17503_11_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_left.bind (run row17503Orientation.signs 8 0x809490a2a251a941a041a98091402130321051a840989184908490a2905284a192a140a1a0813251a94191802130))).map Grid.toRows)
private def box17503_11_gram989_run0 : Option (Grid 11) := box17503_11_gram989_run0Rows.map Grid.ofRows
private theorem box17503_11_gram989_run0_eq : (box17503_11_gram988_left.bind (run row17503Orientation.signs 8 0x809490a2a251a941a041a98091402130321051a840989184908490a2905284a192a140a1a0813251a94191802130)) = box17503_11_gram989_run0 := by decide +kernel

private def box17503_11_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram989_run0.bind (run row17503Orientation.signs 8 0x809490a2a251a941a041a98091402130321051a840989184908490a29052))).map Grid.toRows)
private def box17503_11_gram989_run8 : Option (Grid 11) := box17503_11_gram989_run8Rows.map Grid.ofRows
private theorem box17503_11_gram989_run8_eq : (box17503_11_gram989_run0.bind (run row17503Orientation.signs 8 0x809490a2a251a941a041a98091402130321051a840989184908490a29052)) = box17503_11_gram989_run8 := by decide +kernel

private def box17503_11_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram989_run8.bind (run row17503Orientation.signs 7 0x809490a2a251a941a041a9809140))).map Grid.toRows)
private def box17503_11_gram989_run16 : Option (Grid 11) := box17503_11_gram989_run16Rows.map Grid.ofRows
private theorem box17503_11_gram989_run16_eq : (box17503_11_gram989_run8.bind (run row17503Orientation.signs 7 0x809490a2a251a941a041a9809140)) = box17503_11_gram989_run16 := by decide +kernel

private theorem box17503_11_gram989_run : box17503_11_gram988_left.bind (run row17503Orientation.signs 23 0x809490a2a251a941a041a98091402130321051a840989184908490a2905284a192a140a1a0813251a94191802130) = box17503_11_gram989_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2a251a941a041a98091402130321051a840989184908490a2905284a192a140a1a0813251a94191802130 box17503_11_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2a251a941a041a98091402130321051a840989184908490a29052 box17503_11_gram989_run8_eq (box17503_11_gram989_run16_eq))

def box17503_11_gram989 : Tree 11 := .close 23 0x809490a2a251a941a041a98091402130321051a840989184908490a2905284a192a140a1a0813251a94191802130
private theorem box17503_11_gram989_checked : box17503_11_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram988_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram989_run (by decide +kernel)

private def box17503_11_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram988_right.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1a38172513251a9418231918021306120))).map Grid.toRows)
private def box17503_11_gram990_run0 : Option (Grid 11) := box17503_11_gram990_run0Rows.map Grid.ofRows
private theorem box17503_11_gram990_run0_eq : (box17503_11_gram988_right.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1a38172513251a9418231918021306120)) = box17503_11_gram990_run0 := by decide +kernel

private def box17503_11_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1))).map Grid.toRows)
private def box17503_11_gram990_run8 : Option (Grid 11) := box17503_11_gram990_run8Rows.map Grid.ofRows
private theorem box17503_11_gram990_run8_eq : (box17503_11_gram990_run0.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1)) = box17503_11_gram990_run8 := by decide +kernel

private def box17503_11_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a285))).map Grid.toRows)
private def box17503_11_gram990_run16 : Option (Grid 11) := box17503_11_gram990_run16Rows.map Grid.ofRows
private theorem box17503_11_gram990_run16_eq : (box17503_11_gram990_run8.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a285)) = box17503_11_gram990_run16 := by decide +kernel

private def box17503_11_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram990_run16.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a143817251))).map Grid.toRows)
private def box17503_11_gram990_run24 : Option (Grid 11) := box17503_11_gram990_run24Rows.map Grid.ofRows
private theorem box17503_11_gram990_run24_eq : (box17503_11_gram990_run16.bind (run row17503Orientation.signs 8 0x321032a993a8927621766194718364536592637297a187a154a192a143817251)) = box17503_11_gram990_run24 := by decide +kernel

private def box17503_11_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram990_run24.bind (run row17503Orientation.signs 8 0x321032a993a892762176619471836453))).map Grid.toRows)
private def box17503_11_gram990_run32 : Option (Grid 11) := box17503_11_gram990_run32Rows.map Grid.ofRows
private theorem box17503_11_gram990_run32_eq : (box17503_11_gram990_run24.bind (run row17503Orientation.signs 8 0x321032a993a892762176619471836453)) = box17503_11_gram990_run32 := by decide +kernel

private theorem box17503_11_gram990_run : box17503_11_gram988_right.bind (run row17503Orientation.signs 40 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1a38172513251a9418231918021306120) = box17503_11_gram990_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1a38172513251a9418231918021306120 box17503_11_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1 box17503_11_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a285 box17503_11_gram990_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a993a8927621766194718364536592637297a187a154a192a143817251 box17503_11_gram990_run24_eq (box17503_11_gram990_run32_eq))))

def box17503_11_gram990 : Tree 11 := .close 40 0x321032a993a8927621766194718364536592637297a187a154a192a1438172513251a9419180213053a851a87296a28591a487a371839762905287a184a192a1a38172513251a9418231918021306120
private theorem box17503_11_gram990_checked : box17503_11_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram988_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram990_run (by decide +kernel)

def box17503_11_gram988 : Tree 11 := .split 56 0xa285905292a132518231502191802130321021303210a285905292a132518231502121303210a285325182312130321032512130321032512130321032512130325121303210325121303210325121a087a5a943954375a154a193814381a251215053a891a851a850a884a1a381a081 1 10 (118280064807941) box17503_11_gram989 box17503_11_gram990
private theorem box17503_11_gram988_checked : box17503_11_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram984_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram988_run box17503_11_gram988_left_eq box17503_11_gram988_right_eq box17503_11_gram989_checked box17503_11_gram990_checked

def box17503_11_gram984 : Tree 11 := .split 10 0x908190a1a941a031903191a8a3819381a0818031 8 10 (-105803749436503) box17503_11_gram985 box17503_11_gram988
private theorem box17503_11_gram984_checked : box17503_11_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram980_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram984_run box17503_11_gram984_left_eq box17503_11_gram984_right_eq box17503_11_gram985_checked box17503_11_gram988_checked

def box17503_11_gram980 : Tree 11 := .split 4 0xa94191a891a451a4 1 8 (163049309957412) box17503_11_gram981 box17503_11_gram984
private theorem box17503_11_gram980_checked : box17503_11_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram972_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram980_run box17503_11_gram980_left_eq box17503_11_gram980_right_eq box17503_11_gram981_checked box17503_11_gram984_checked

def box17503_11_gram972 : Tree 11 := .split 0 0x0 1 10 (112041907122222) box17503_11_gram973 box17503_11_gram980
theorem box17503_11_gram972_checked : box17503_11_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram958_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram972_run box17503_11_gram972_left_eq box17503_11_gram972_right_eq box17503_11_gram973_checked box17503_11_gram980_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
