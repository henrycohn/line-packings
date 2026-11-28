module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram465_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_1_gram466_run0 : Option (Grid 11) := box17503_1_gram466_run0Rows.map Grid.ofRows
private theorem box17503_1_gram466_run0_eq : (box17503_1_gram465_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_1_gram466_run0 := by decide +kernel

private theorem box17503_1_gram466_run : box17503_1_gram465_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_1_gram466_run0 :=
  box17503_1_gram466_run0_eq

private def box17503_1_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram466_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram466_left : Option (Grid 11) := box17503_1_gram466_leftRows.map Grid.ofRows
private theorem box17503_1_gram466_left_eq : splitChild? row17503Orientation.signs box17503_1_gram466_run0 0 0 1 8 (170019590148610) false = box17503_1_gram466_left := by decide +kernel

private def box17503_1_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram466_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram466_right : Option (Grid 11) := box17503_1_gram466_rightRows.map Grid.ofRows
private theorem box17503_1_gram466_right_eq : splitChild? row17503Orientation.signs box17503_1_gram466_run0 0 0 1 8 (170019590148610) true = box17503_1_gram466_right := by decide +kernel

private def box17503_1_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram466_left.bind (run row17503Orientation.signs 2 0x75a851a8))).map Grid.toRows)
private def box17503_1_gram467_run0 : Option (Grid 11) := box17503_1_gram467_run0Rows.map Grid.ofRows
private theorem box17503_1_gram467_run0_eq : (box17503_1_gram466_left.bind (run row17503Orientation.signs 2 0x75a851a8)) = box17503_1_gram467_run0 := by decide +kernel

private theorem box17503_1_gram467_run : box17503_1_gram466_left.bind (run row17503Orientation.signs 2 0x75a851a8) = box17503_1_gram467_run0 :=
  box17503_1_gram467_run0_eq

private def box17503_1_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram467_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram467_left : Option (Grid 11) := box17503_1_gram467_leftRows.map Grid.ofRows
private theorem box17503_1_gram467_left_eq : splitChild? row17503Orientation.signs box17503_1_gram467_run0 0 0 1 10 (104364364575780) false = box17503_1_gram467_left := by decide +kernel

private def box17503_1_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram467_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram467_right : Option (Grid 11) := box17503_1_gram467_rightRows.map Grid.ofRows
private theorem box17503_1_gram467_right_eq : splitChild? row17503Orientation.signs box17503_1_gram467_run0 0 0 1 10 (104364364575780) true = box17503_1_gram467_right := by decide +kernel

private def box17503_1_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram467_left.bind (run row17503Orientation.signs 2 0x75a1a371))).map Grid.toRows)
private def box17503_1_gram468_run0 : Option (Grid 11) := box17503_1_gram468_run0Rows.map Grid.ofRows
private theorem box17503_1_gram468_run0_eq : (box17503_1_gram467_left.bind (run row17503Orientation.signs 2 0x75a1a371)) = box17503_1_gram468_run0 := by decide +kernel

private theorem box17503_1_gram468_run : box17503_1_gram467_left.bind (run row17503Orientation.signs 2 0x75a1a371) = box17503_1_gram468_run0 :=
  box17503_1_gram468_run0_eq

private def box17503_1_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram468_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram468_left : Option (Grid 11) := box17503_1_gram468_leftRows.map Grid.ofRows
private theorem box17503_1_gram468_left_eq : splitChild? row17503Orientation.signs box17503_1_gram468_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram468_left := by decide +kernel

private def box17503_1_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram468_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram468_right : Option (Grid 11) := box17503_1_gram468_rightRows.map Grid.ofRows
private theorem box17503_1_gram468_right_eq : splitChild? row17503Orientation.signs box17503_1_gram468_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram468_right := by decide +kernel

private def box17503_1_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram468_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_1_gram469_run0 : Option (Grid 11) := box17503_1_gram469_run0Rows.map Grid.ofRows
private theorem box17503_1_gram469_run0_eq : (box17503_1_gram468_left.bind (run row17503Orientation.signs 8 0x97a154a1a94153a891a851a882a5a28584a1)) = box17503_1_gram469_run0 := by decide +kernel

private def box17503_1_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram469_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_1_gram469_run8 : Option (Grid 11) := box17503_1_gram469_run8Rows.map Grid.ofRows
private theorem box17503_1_gram469_run8_eq : (box17503_1_gram469_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_1_gram469_run8 := by decide +kernel

private theorem box17503_1_gram469_run : box17503_1_gram468_left.bind (run row17503Orientation.signs 9 0x97a154a1a94153a891a851a882a5a28584a1) = box17503_1_gram469_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a154a1a94153a891a851a882a5a28584a1 box17503_1_gram469_run0_eq (box17503_1_gram469_run8_eq)

private def box17503_1_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram469_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram469_left : Option (Grid 11) := box17503_1_gram469_leftRows.map Grid.ofRows
private theorem box17503_1_gram469_left_eq : splitChild? row17503Orientation.signs box17503_1_gram469_run8 0 0 1 8 (157490653191744) false = box17503_1_gram469_left := by decide +kernel

private def box17503_1_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram469_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram469_right : Option (Grid 11) := box17503_1_gram469_rightRows.map Grid.ofRows
private theorem box17503_1_gram469_right_eq : splitChild? row17503Orientation.signs box17503_1_gram469_run8 0 0 1 8 (157490653191744) true = box17503_1_gram469_right := by decide +kernel

private def box17503_1_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram469_left.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198a083954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram470_run0 : Option (Grid 11) := box17503_1_gram470_run0Rows.map Grid.ofRows
private theorem box17503_1_gram470_run0_eq : (box17503_1_gram469_left.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198a083954384a1a38193814381a0818031)) = box17503_1_gram470_run0 := by decide +kernel

private def box17503_1_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram470_run0.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198))).map Grid.toRows)
private def box17503_1_gram470_run8 : Option (Grid 11) := box17503_1_gram470_run8Rows.map Grid.ofRows
private theorem box17503_1_gram470_run8_eq : (box17503_1_gram470_run0.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198)) = box17503_1_gram470_run8 := by decide +kernel

private def box17503_1_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram470_run8.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a1))).map Grid.toRows)
private def box17503_1_gram470_run16 : Option (Grid 11) := box17503_1_gram470_run16Rows.map Grid.ofRows
private theorem box17503_1_gram470_run16_eq : (box17503_1_gram470_run8.bind (run row17503Orientation.signs 8 0x52a1a291a25121305120a210321021a932a850a89276a985954354a1)) = box17503_1_gram470_run16 := by decide +kernel

private def box17503_1_gram470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram470_run16.bind (run row17503Orientation.signs 6 0x52a1a291a25121305120a210))).map Grid.toRows)
private def box17503_1_gram470_run24 : Option (Grid 11) := box17503_1_gram470_run24Rows.map Grid.ofRows
private theorem box17503_1_gram470_run24_eq : (box17503_1_gram470_run16.bind (run row17503Orientation.signs 6 0x52a1a291a25121305120a210)) = box17503_1_gram470_run24 := by decide +kernel

private theorem box17503_1_gram470_run : box17503_1_gram469_left.bind (run row17503Orientation.signs 30 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198a083954384a1a38193814381a0818031) = box17503_1_gram470_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198a083954384a1a38193814381a0818031 box17503_1_gram470_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198 box17503_1_gram470_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x52a1a291a25121305120a210321021a932a850a89276a985954354a1 box17503_1_gram470_run16_eq (box17503_1_gram470_run24_eq)))

def box17503_1_gram470 : Tree 11 := .close 30 0x52a1a291a25121305120a210321021a932a850a89276a985954354a172a14381a081a25121a053a851a85198a083954384a1a38193814381a0818031
private theorem box17503_1_gram470_checked : box17503_1_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram469_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram470_run (by decide +kernel)

private def box17503_1_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram469_right.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a8519891847453954384a1a38193814381a081408184318031))).map Grid.toRows)
private def box17503_1_gram471_run0 : Option (Grid 11) := box17503_1_gram471_run0Rows.map Grid.ofRows
private theorem box17503_1_gram471_run0_eq : (box17503_1_gram469_right.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a8519891847453954384a1a38193814381a081408184318031)) = box17503_1_gram471_run0 := by decide +kernel

private def box17503_1_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run0.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a85198918474539543))).map Grid.toRows)
private def box17503_1_gram471_run8 : Option (Grid 11) := box17503_1_gram471_run8Rows.map Grid.ofRows
private theorem box17503_1_gram471_run8_eq : (box17503_1_gram471_run0.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a85198918474539543)) = box17503_1_gram471_run8 := by decide +kernel

private def box17503_1_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run8.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041))).map Grid.toRows)
private def box17503_1_gram471_run16 : Option (Grid 11) := box17503_1_gram471_run16Rows.map Grid.ofRows
private theorem box17503_1_gram471_run16_eq : (box17503_1_gram471_run8.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041)) = box17503_1_gram471_run16 := by decide +kernel

private def box17503_1_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run16.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4))).map Grid.toRows)
private def box17503_1_gram471_run24 : Option (Grid 11) := box17503_1_gram471_run24Rows.map Grid.ofRows
private theorem box17503_1_gram471_run24_eq : (box17503_1_gram471_run16.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4)) = box17503_1_gram471_run24 := by decide +kernel

private def box17503_1_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run24.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941))).map Grid.toRows)
private def box17503_1_gram471_run32 : Option (Grid 11) := box17503_1_gram471_run32Rows.map Grid.ofRows
private theorem box17503_1_gram471_run32_eq : (box17503_1_gram471_run24.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941)) = box17503_1_gram471_run32 := by decide +kernel

private def box17503_1_gram471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run32.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543))).map Grid.toRows)
private def box17503_1_gram471_run40 : Option (Grid 11) := box17503_1_gram471_run40Rows.map Grid.ofRows
private theorem box17503_1_gram471_run40_eq : (box17503_1_gram471_run32.bind (run row17503Orientation.signs 8 0x543254a15120321021a953a8519842969276a98591a49543)) = box17503_1_gram471_run40 := by decide +kernel

private def box17503_1_gram471_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram471_run40.bind (run row17503Orientation.signs 4 0x543254a151203210))).map Grid.toRows)
private def box17503_1_gram471_run48 : Option (Grid 11) := box17503_1_gram471_run48Rows.map Grid.ofRows
private theorem box17503_1_gram471_run48_eq : (box17503_1_gram471_run40.bind (run row17503Orientation.signs 4 0x543254a151203210)) = box17503_1_gram471_run48 := by decide +kernel

private theorem box17503_1_gram471_run : box17503_1_gram469_right.bind (run row17503Orientation.signs 52 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a8519891847453954384a1a38193814381a081408184318031) = box17503_1_gram471_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a8519891847453954384a1a38193814381a081408184318031 box17503_1_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a85198918474539543 box17503_1_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041 box17503_1_gram471_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4 box17503_1_gram471_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941 box17503_1_gram471_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x543254a15120321021a953a8519842969276a98591a49543 box17503_1_gram471_run40_eq (box17503_1_gram471_run48_eq))))))

def box17503_1_gram471 : Tree 11 := .close 52 0x543254a15120321021a953a8519842969276a98591a49543504397a154a192a1a25172514251a941a34121a053a891a8519864a7a98571a4954375a174a154a193814381a341a041403153a891a851a8519891847453954384a1a38193814381a081408184318031
private theorem box17503_1_gram471_checked : box17503_1_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram469_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram471_run (by decide +kernel)

def box17503_1_gram469 : Tree 11 := .split 9 0x97a154a1a94153a891a851a882a5a28584a1 1 8 (157490653191744) box17503_1_gram470 box17503_1_gram471
private theorem box17503_1_gram469_checked : box17503_1_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram468_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram469_run box17503_1_gram469_left_eq box17503_1_gram469_right_eq box17503_1_gram470_checked box17503_1_gram471_checked

private def box17503_1_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram468_right.bind (run row17503Orientation.signs 8 0x903154a19381a03153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram472_run0 : Option (Grid 11) := box17503_1_gram472_run0Rows.map Grid.ofRows
private theorem box17503_1_gram472_run0_eq : (box17503_1_gram468_right.bind (run row17503Orientation.signs 8 0x903154a19381a03153a891a851a884a1a381)) = box17503_1_gram472_run0 := by decide +kernel

private def box17503_1_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram472_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_1_gram472_run8 : Option (Grid 11) := box17503_1_gram472_run8Rows.map Grid.ofRows
private theorem box17503_1_gram472_run8_eq : (box17503_1_gram472_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_1_gram472_run8 := by decide +kernel

private theorem box17503_1_gram472_run : box17503_1_gram468_right.bind (run row17503Orientation.signs 9 0x903154a19381a03153a891a851a884a1a381) = box17503_1_gram472_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a19381a03153a891a851a884a1a381 box17503_1_gram472_run0_eq (box17503_1_gram472_run8_eq)

private def box17503_1_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram472_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram472_left : Option (Grid 11) := box17503_1_gram472_leftRows.map Grid.ofRows
private theorem box17503_1_gram472_left_eq : splitChild? row17503Orientation.signs box17503_1_gram472_run8 0 0 1 8 (157490653191744) false = box17503_1_gram472_left := by decide +kernel

private def box17503_1_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram472_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram472_right : Option (Grid 11) := box17503_1_gram472_rightRows.map Grid.ofRows
private theorem box17503_1_gram472_right_eq : splitChild? row17503Orientation.signs box17503_1_gram472_run8 0 0 1 8 (157490653191744) true = box17503_1_gram472_right := by decide +kernel

private def box17503_1_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram472_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_1_gram473_run0 : Option (Grid 11) := box17503_1_gram473_run0Rows.map Grid.ofRows
private theorem box17503_1_gram473_run0_eq : (box17503_1_gram472_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031)) = box17503_1_gram473_run0 := by decide +kernel

private def box17503_1_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram473_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980215051a850a8))).map Grid.toRows)
private def box17503_1_gram473_run8 : Option (Grid 11) := box17503_1_gram473_run8Rows.map Grid.ofRows
private theorem box17503_1_gram473_run8_eq : (box17503_1_gram473_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980215051a850a8)) = box17503_1_gram473_run8 := by decide +kernel

private def box17503_1_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram473_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_1_gram473_run16 : Option (Grid 11) := box17503_1_gram473_run16Rows.map Grid.ofRows
private theorem box17503_1_gram473_run16_eq : (box17503_1_gram473_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_1_gram473_run16 := by decide +kernel

private theorem box17503_1_gram473_run : box17503_1_gram472_left.bind (run row17503Orientation.signs 17 0x927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031) = box17503_1_gram473_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031 box17503_1_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927697a192a172a1a251a980215051a850a8 box17503_1_gram473_run8_eq (box17503_1_gram473_run16_eq))

def box17503_1_gram473 : Tree 11 := .close 17 0x927697a192a172a1a251a980215051a850a89184908484a190a140a1a981a0818031
private theorem box17503_1_gram473_checked : box17503_1_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram472_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram473_run (by decide +kernel)

private def box17503_1_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram472_right.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a184a190a140a1a981a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram474_run0 : Option (Grid 11) := box17503_1_gram474_run0Rows.map Grid.ofRows
private theorem box17503_1_gram474_run0_eq : (box17503_1_gram472_right.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a184a190a140a1a981a3814381a0818031)) = box17503_1_gram474_run0 := by decide +kernel

private def box17503_1_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run0.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a1))).map Grid.toRows)
private def box17503_1_gram474_run8 : Option (Grid 11) := box17503_1_gram474_run8Rows.map Grid.ofRows
private theorem box17503_1_gram474_run8_eq : (box17503_1_gram474_run0.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a1)) = box17503_1_gram474_run8 := by decide +kernel

private def box17503_1_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run8.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a8))).map Grid.toRows)
private def box17503_1_gram474_run16 : Option (Grid 11) := box17503_1_gram474_run16Rows.map Grid.ofRows
private theorem box17503_1_gram474_run16_eq : (box17503_1_gram474_run8.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a8)) = box17503_1_gram474_run16 := by decide +kernel

private def box17503_1_gram474_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run16.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1))).map Grid.toRows)
private def box17503_1_gram474_run24 : Option (Grid 11) := box17503_1_gram474_run24Rows.map Grid.ofRows
private theorem box17503_1_gram474_run24_eq : (box17503_1_gram474_run16.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1)) = box17503_1_gram474_run24 := by decide +kernel

private def box17503_1_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run24.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a285))).map Grid.toRows)
private def box17503_1_gram474_run32 : Option (Grid 11) := box17503_1_gram474_run32Rows.map Grid.ofRows
private theorem box17503_1_gram474_run32_eq : (box17503_1_gram474_run24.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a285)) = box17503_1_gram474_run32 := by decide +kernel

private def box17503_1_gram474_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run32.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130))).map Grid.toRows)
private def box17503_1_gram474_run40 : Option (Grid 11) := box17503_1_gram474_run40Rows.map Grid.ofRows
private theorem box17503_1_gram474_run40_eq : (box17503_1_gram474_run32.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130)) = box17503_1_gram474_run40 := by decide +kernel

private def box17503_1_gram474_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run40.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a1))).map Grid.toRows)
private def box17503_1_gram474_run48 : Option (Grid 11) := box17503_1_gram474_run48Rows.map Grid.ofRows
private theorem box17503_1_gram474_run48_eq : (box17503_1_gram474_run40.bind (run row17503Orientation.signs 8 0x907660847093708390a286929762905287a192a172a1)) = box17503_1_gram474_run48 := by decide +kernel

private def box17503_1_gram474_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram474_run48.bind (run row17503Orientation.signs 3 0x907660847093))).map Grid.toRows)
private def box17503_1_gram474_run56 : Option (Grid 11) := box17503_1_gram474_run56Rows.map Grid.ofRows
private theorem box17503_1_gram474_run56_eq : (box17503_1_gram474_run48.bind (run row17503Orientation.signs 3 0x907660847093)) = box17503_1_gram474_run56 := by decide +kernel

private theorem box17503_1_gram474_run : box17503_1_gram472_right.bind (run row17503Orientation.signs 59 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a184a190a140a1a981a3814381a0818031) = box17503_1_gram474_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a184a190a140a1a981a3814381a0818031 box17503_1_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a1 box17503_1_gram474_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a8 box17503_1_gram474_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1 box17503_1_gram474_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a285 box17503_1_gram474_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130 box17503_1_gram474_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x907660847093708390a286929762905287a192a172a1 box17503_1_gram474_run48_eq (box17503_1_gram474_run56_eq)))))))

def box17503_1_gram474 : Tree 11 := .close 59 0x907660847093708390a286929762905287a192a172a19781938190818271a251a94187312130321032a891a851a872969276a985a28571a49543605297a187a174a154a192a1938143817251a94182a021a0512075a891a851a850a871a4908487a3745387a184a190a140a1a981a3814381a0818031
private theorem box17503_1_gram474_checked : box17503_1_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram472_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram474_run (by decide +kernel)

def box17503_1_gram472 : Tree 11 := .split 9 0x903154a19381a03153a891a851a884a1a381 1 8 (157490653191744) box17503_1_gram473 box17503_1_gram474
private theorem box17503_1_gram472_checked : box17503_1_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram472_run box17503_1_gram472_left_eq box17503_1_gram472_right_eq box17503_1_gram473_checked box17503_1_gram474_checked

def box17503_1_gram468 : Tree 11 := .split 2 0x75a1a371 8 10 (-130282393000512) box17503_1_gram469 box17503_1_gram472
private theorem box17503_1_gram468_checked : box17503_1_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram467_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram468_run box17503_1_gram468_left_eq box17503_1_gram468_right_eq box17503_1_gram469_checked box17503_1_gram472_checked

private def box17503_1_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram467_right.bind (run row17503Orientation.signs 3 0x75a191a451a4))).map Grid.toRows)
private def box17503_1_gram475_run0 : Option (Grid 11) := box17503_1_gram475_run0Rows.map Grid.ofRows
private theorem box17503_1_gram475_run0_eq : (box17503_1_gram467_right.bind (run row17503Orientation.signs 3 0x75a191a451a4)) = box17503_1_gram475_run0 := by decide +kernel

private theorem box17503_1_gram475_run : box17503_1_gram467_right.bind (run row17503Orientation.signs 3 0x75a191a451a4) = box17503_1_gram475_run0 :=
  box17503_1_gram475_run0_eq

private def box17503_1_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram475_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram475_left : Option (Grid 11) := box17503_1_gram475_leftRows.map Grid.ofRows
private theorem box17503_1_gram475_left_eq : splitChild? row17503Orientation.signs box17503_1_gram475_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram475_left := by decide +kernel

private def box17503_1_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram475_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram475_right : Option (Grid 11) := box17503_1_gram475_rightRows.map Grid.ofRows
private theorem box17503_1_gram475_right_eq : splitChild? row17503Orientation.signs box17503_1_gram475_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram475_right := by decide +kernel

private def box17503_1_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram475_left.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381))).map Grid.toRows)
private def box17503_1_gram476_run0 : Option (Grid 11) := box17503_1_gram476_run0Rows.map Grid.ofRows
private theorem box17503_1_gram476_run0_eq : (box17503_1_gram475_left.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381)) = box17503_1_gram476_run0 := by decide +kernel

private def box17503_1_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram476_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a19381))).map Grid.toRows)
private def box17503_1_gram476_run8 : Option (Grid 11) := box17503_1_gram476_run8Rows.map Grid.ofRows
private theorem box17503_1_gram476_run8_eq : (box17503_1_gram476_run0.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a19381)) = box17503_1_gram476_run8 := by decide +kernel

private def box17503_1_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram476_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a49543))).map Grid.toRows)
private def box17503_1_gram476_run16 : Option (Grid 11) := box17503_1_gram476_run16Rows.map Grid.ofRows
private theorem box17503_1_gram476_run16_eq : (box17503_1_gram476_run8.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a49543)) = box17503_1_gram476_run16 := by decide +kernel

private def box17503_1_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram476_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183))).map Grid.toRows)
private def box17503_1_gram476_run24 : Option (Grid 11) := box17503_1_gram476_run24Rows.map Grid.ofRows
private theorem box17503_1_gram476_run24_eq : (box17503_1_gram476_run16.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183)) = box17503_1_gram476_run24 := by decide +kernel

private def box17503_1_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram476_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a85198429692769543))).map Grid.toRows)
private def box17503_1_gram476_run32 : Option (Grid 11) := box17503_1_gram476_run32Rows.map Grid.ofRows
private theorem box17503_1_gram476_run32_eq : (box17503_1_gram476_run24.bind (run row17503Orientation.signs 8 0x42934253924354a142512130321021a953a85198429692769543)) = box17503_1_gram476_run32 := by decide +kernel

private def box17503_1_gram476_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram476_run32.bind (run row17503Orientation.signs 5 0x42934253924354a14251))).map Grid.toRows)
private def box17503_1_gram476_run40 : Option (Grid 11) := box17503_1_gram476_run40Rows.map Grid.ofRows
private theorem box17503_1_gram476_run40_eq : (box17503_1_gram476_run32.bind (run row17503Orientation.signs 5 0x42934253924354a14251)) = box17503_1_gram476_run40 := by decide +kernel

private theorem box17503_1_gram476_run : box17503_1_gram475_left.bind (run row17503Orientation.signs 45 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381) = box17503_1_gram476_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381 box17503_1_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a19381 box17503_1_gram476_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a49543 box17503_1_gram476_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183 box17503_1_gram476_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x42934253924354a142512130321021a953a85198429692769543 box17503_1_gram476_run32_eq (box17503_1_gram476_run40_eq)))))

def box17503_1_gram476 : Tree 11 := .close 45 0x42934253924354a142512130321021a953a8519842969276954397a154a1a371725153a8519864a77183954387a175a154a1a371519871a4954374a154a174515198954354a192a193814381a94153a891a851a8a28584a1a381
private theorem box17503_1_gram476_checked : box17503_1_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram475_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram476_run (by decide +kernel)

private def box17503_1_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram475_right.bind (run row17503Orientation.signs 5 0x97a154a1a94191a851a8))).map Grid.toRows)
private def box17503_1_gram477_run0 : Option (Grid 11) := box17503_1_gram477_run0Rows.map Grid.ofRows
private theorem box17503_1_gram477_run0_eq : (box17503_1_gram475_right.bind (run row17503Orientation.signs 5 0x97a154a1a94191a851a8)) = box17503_1_gram477_run0 := by decide +kernel

private theorem box17503_1_gram477_run : box17503_1_gram475_right.bind (run row17503Orientation.signs 5 0x97a154a1a94191a851a8) = box17503_1_gram477_run0 :=
  box17503_1_gram477_run0_eq

private def box17503_1_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram477_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram477_left : Option (Grid 11) := box17503_1_gram477_leftRows.map Grid.ofRows
private theorem box17503_1_gram477_left_eq : splitChild? row17503Orientation.signs box17503_1_gram477_run0 0 0 1 8 (157490653191744) false = box17503_1_gram477_left := by decide +kernel

private def box17503_1_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram477_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram477_right : Option (Grid 11) := box17503_1_gram477_rightRows.map Grid.ofRows
private theorem box17503_1_gram477_right_eq : splitChild? row17503Orientation.signs box17503_1_gram477_run0 0 0 1 8 (157490653191744) true = box17503_1_gram477_right := by decide +kernel

private def box17503_1_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram477_left.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a850a887a3a08387a1a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram478_run0 : Option (Grid 11) := box17503_1_gram478_run0Rows.map Grid.ofRows
private theorem box17503_1_gram478_run0_eq : (box17503_1_gram477_left.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a850a887a3a08387a1a3819381a0818031)) = box17503_1_gram478_run0 := by decide +kernel

private def box17503_1_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram478_run0.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a8))).map Grid.toRows)
private def box17503_1_gram478_run8 : Option (Grid 11) := box17503_1_gram478_run8Rows.map Grid.ofRows
private theorem box17503_1_gram478_run8_eq : (box17503_1_gram478_run0.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a8)) = box17503_1_gram478_run8 := by decide +kernel

private def box17503_1_gram478_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram478_run8.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a1))).map Grid.toRows)
private def box17503_1_gram478_run16 : Option (Grid 11) := box17503_1_gram478_run16Rows.map Grid.ofRows
private theorem box17503_1_gram478_run16_eq : (box17503_1_gram478_run8.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a1)) = box17503_1_gram478_run16 := by decide +kernel

private def box17503_1_gram478_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram478_run16.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276))).map Grid.toRows)
private def box17503_1_gram478_run24 : Option (Grid 11) := box17503_1_gram478_run24Rows.map Grid.ofRows
private theorem box17503_1_gram478_run24_eq : (box17503_1_gram478_run16.bind (run row17503Orientation.signs 8 0x976292a19781a2517251a94187312130321032a891a872969276)) = box17503_1_gram478_run24 := by decide +kernel

private def box17503_1_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram478_run24.bind (run row17503Orientation.signs 5 0x976292a19781a2517251))).map Grid.toRows)
private def box17503_1_gram478_run32 : Option (Grid 11) := box17503_1_gram478_run32Rows.map Grid.ofRows
private theorem box17503_1_gram478_run32_eq : (box17503_1_gram478_run24.bind (run row17503Orientation.signs 5 0x976292a19781a2517251)) = box17503_1_gram478_run32 := by decide +kernel

private theorem box17503_1_gram478_run : box17503_1_gram477_left.bind (run row17503Orientation.signs 37 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a850a887a3a08387a1a3819381a0818031) = box17503_1_gram478_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a850a887a3a08387a1a3819381a0818031 box17503_1_gram478_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a8 box17503_1_gram478_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a1 box17503_1_gram478_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976292a19781a2517251a94187312130321032a891a872969276 box17503_1_gram478_run24_eq (box17503_1_gram478_run32_eq))))

def box17503_1_gram478 : Tree 11 := .close 37 0x976292a19781a2517251a94187312130321032a891a872969276a98571a4954387a175a174a154a192a143817451a2517251215075a853a851a850a887a3a08387a1a3819381a0818031
private theorem box17503_1_gram478_checked : box17503_1_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram477_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram478_run (by decide +kernel)

private def box17503_1_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram477_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a1938143817451a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram479_run0 : Option (Grid 11) := box17503_1_gram479_run0Rows.map Grid.ofRows
private theorem box17503_1_gram479_run0_eq : (box17503_1_gram477_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a1938143817451a94153a891a851a884a1a381)) = box17503_1_gram479_run0 := by decide +kernel

private def box17503_1_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram479_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a19381))).map Grid.toRows)
private def box17503_1_gram479_run8 : Option (Grid 11) := box17503_1_gram479_run8Rows.map Grid.ofRows
private theorem box17503_1_gram479_run8_eq : (box17503_1_gram479_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a19381)) = box17503_1_gram479_run8 := by decide +kernel

private def box17503_1_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram479_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a251))).map Grid.toRows)
private def box17503_1_gram479_run16 : Option (Grid 11) := box17503_1_gram479_run16Rows.map Grid.ofRows
private theorem box17503_1_gram479_run16_eq : (box17503_1_gram479_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a251)) = box17503_1_gram479_run16 := by decide +kernel

private theorem box17503_1_gram479_run : box17503_1_gram477_right.bind (run row17503Orientation.signs 24 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a1938143817451a94153a891a851a884a1a381) = box17503_1_gram479_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a1938143817451a94153a891a851a884a1a381 box17503_1_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a19381 box17503_1_gram479_run8_eq (box17503_1_gram479_run16_eq))

def box17503_1_gram479 : Tree 11 := .close 24 0x321032a921a9927697a491a474a1a25172515198a98571a4954374a154a1938143817451a94153a891a851a884a1a381
private theorem box17503_1_gram479_checked : box17503_1_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram477_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram479_run (by decide +kernel)

def box17503_1_gram477 : Tree 11 := .split 5 0x97a154a1a94191a851a8 1 8 (157490653191744) box17503_1_gram478 box17503_1_gram479
private theorem box17503_1_gram477_checked : box17503_1_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram475_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram477_run box17503_1_gram477_left_eq box17503_1_gram477_right_eq box17503_1_gram478_checked box17503_1_gram479_checked

def box17503_1_gram475 : Tree 11 := .split 3 0x75a191a451a4 8 10 (-130282393000512) box17503_1_gram476 box17503_1_gram477
private theorem box17503_1_gram475_checked : box17503_1_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram467_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram475_run box17503_1_gram475_left_eq box17503_1_gram475_right_eq box17503_1_gram476_checked box17503_1_gram477_checked

def box17503_1_gram467 : Tree 11 := .split 2 0x75a851a8 1 10 (104364364575780) box17503_1_gram468 box17503_1_gram475
private theorem box17503_1_gram467_checked : box17503_1_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram466_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram467_run box17503_1_gram467_left_eq box17503_1_gram467_right_eq box17503_1_gram468_checked box17503_1_gram475_checked

private def box17503_1_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram466_right.bind (run row17503Orientation.signs 5 0x438175a851a884a18431))).map Grid.toRows)
private def box17503_1_gram480_run0 : Option (Grid 11) := box17503_1_gram480_run0Rows.map Grid.ofRows
private theorem box17503_1_gram480_run0_eq : (box17503_1_gram466_right.bind (run row17503Orientation.signs 5 0x438175a851a884a18431)) = box17503_1_gram480_run0 := by decide +kernel

private theorem box17503_1_gram480_run : box17503_1_gram466_right.bind (run row17503Orientation.signs 5 0x438175a851a884a18431) = box17503_1_gram480_run0 :=
  box17503_1_gram480_run0_eq

private def box17503_1_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram480_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram480_left : Option (Grid 11) := box17503_1_gram480_leftRows.map Grid.ofRows
private theorem box17503_1_gram480_left_eq : splitChild? row17503Orientation.signs box17503_1_gram480_run0 0 0 1 10 (104364364575780) false = box17503_1_gram480_left := by decide +kernel

private def box17503_1_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram480_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram480_right : Option (Grid 11) := box17503_1_gram480_rightRows.map Grid.ofRows
private theorem box17503_1_gram480_right_eq : splitChild? row17503Orientation.signs box17503_1_gram480_run0 0 0 1 10 (104364364575780) true = box17503_1_gram480_right := by decide +kernel

private def box17503_1_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram480_left.bind (run row17503Orientation.signs 6 0x54a1438151a875a184a1a371))).map Grid.toRows)
private def box17503_1_gram481_run0 : Option (Grid 11) := box17503_1_gram481_run0Rows.map Grid.ofRows
private theorem box17503_1_gram481_run0_eq : (box17503_1_gram480_left.bind (run row17503Orientation.signs 6 0x54a1438151a875a184a1a371)) = box17503_1_gram481_run0 := by decide +kernel

private theorem box17503_1_gram481_run : box17503_1_gram480_left.bind (run row17503Orientation.signs 6 0x54a1438151a875a184a1a371) = box17503_1_gram481_run0 :=
  box17503_1_gram481_run0_eq

private def box17503_1_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram481_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram481_left : Option (Grid 11) := box17503_1_gram481_leftRows.map Grid.ofRows
private theorem box17503_1_gram481_left_eq : splitChild? row17503Orientation.signs box17503_1_gram481_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram481_left := by decide +kernel

private def box17503_1_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram481_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram481_right : Option (Grid 11) := box17503_1_gram481_rightRows.map Grid.ofRows
private theorem box17503_1_gram481_right_eq : splitChild? row17503Orientation.signs box17503_1_gram481_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram481_right := by decide +kernel

private def box17503_1_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram481_left.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_1_gram482_run0 : Option (Grid 11) := box17503_1_gram482_run0Rows.map Grid.ofRows
private theorem box17503_1_gram482_run0_eq : (box17503_1_gram481_left.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a081)) = box17503_1_gram482_run0 := by decide +kernel

private def box17503_1_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram482_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a941))).map Grid.toRows)
private def box17503_1_gram482_run8 : Option (Grid 11) := box17503_1_gram482_run8Rows.map Grid.ofRows
private theorem box17503_1_gram482_run8_eq : (box17503_1_gram482_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a941)) = box17503_1_gram482_run8 := by decide +kernel

private def box17503_1_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram482_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8))).map Grid.toRows)
private def box17503_1_gram482_run16 : Option (Grid 11) := box17503_1_gram482_run16Rows.map Grid.ofRows
private theorem box17503_1_gram482_run16_eq : (box17503_1_gram482_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8)) = box17503_1_gram482_run16 := by decide +kernel

private def box17503_1_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram482_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a0))).map Grid.toRows)
private def box17503_1_gram482_run24 : Option (Grid 11) := box17503_1_gram482_run24Rows.map Grid.ofRows
private theorem box17503_1_gram482_run24_eq : (box17503_1_gram482_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a387927697a47251873121a0)) = box17503_1_gram482_run24 := by decide +kernel

private def box17503_1_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram482_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_1_gram482_run32 : Option (Grid 11) := box17503_1_gram482_run32Rows.map Grid.ofRows
private theorem box17503_1_gram482_run32_eq : (box17503_1_gram482_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_1_gram482_run32 := by decide +kernel

private theorem box17503_1_gram482_run : box17503_1_gram481_left.bind (run row17503Orientation.signs 33 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a081) = box17503_1_gram482_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a081 box17503_1_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a941 box17503_1_gram482_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8 box17503_1_gram482_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9a387927697a47251873121a0 box17503_1_gram482_run24_eq (box17503_1_gram482_run32_eq))))

def box17503_1_gram482 : Tree 11 := .close 33 0x321032a921a9a387927697a47251873121a05198a98587a175a174a1a041403195a8519871a4954374a154a193814381a94153a891a851a8a285748387a184a1a081
private theorem box17503_1_gram482_checked : box17503_1_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram481_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram482_run (by decide +kernel)

private def box17503_1_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram481_right.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a4954374a154a193817451a94153a891a851a8))).map Grid.toRows)
private def box17503_1_gram483_run0 : Option (Grid 11) := box17503_1_gram483_run0Rows.map Grid.ofRows
private theorem box17503_1_gram483_run0_eq : (box17503_1_gram481_right.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a4954374a154a193817451a94153a891a851a8)) = box17503_1_gram483_run0 := by decide +kernel

private def box17503_1_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram483_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a49543))).map Grid.toRows)
private def box17503_1_gram483_run8 : Option (Grid 11) := box17503_1_gram483_run8Rows.map Grid.ofRows
private theorem box17503_1_gram483_run8_eq : (box17503_1_gram483_run0.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a49543)) = box17503_1_gram483_run8 := by decide +kernel

private def box17503_1_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram483_run8.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a1))).map Grid.toRows)
private def box17503_1_gram483_run16 : Option (Grid 11) := box17503_1_gram483_run16Rows.map Grid.ofRows
private theorem box17503_1_gram483_run16_eq : (box17503_1_gram483_run8.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a1)) = box17503_1_gram483_run16 := by decide +kernel

private def box17503_1_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram483_run16.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198))).map Grid.toRows)
private def box17503_1_gram483_run24 : Option (Grid 11) := box17503_1_gram483_run24Rows.map Grid.ofRows
private theorem box17503_1_gram483_run24_eq : (box17503_1_gram483_run16.bind (run row17503Orientation.signs 8 0x312021a9927697a491a47251a94191a85198)) = box17503_1_gram483_run24 := by decide +kernel

private def box17503_1_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram483_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_1_gram483_run32 : Option (Grid 11) := box17503_1_gram483_run32Rows.map Grid.ofRows
private theorem box17503_1_gram483_run32_eq : (box17503_1_gram483_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_1_gram483_run32 := by decide +kernel

private theorem box17503_1_gram483_run : box17503_1_gram481_right.bind (run row17503Orientation.signs 33 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a4954374a154a193817451a94153a891a851a8) = box17503_1_gram483_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a4954374a154a193817451a94153a891a851a8 box17503_1_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a49543 box17503_1_gram483_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a1 box17503_1_gram483_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a9927697a491a47251a94191a85198 box17503_1_gram483_run24_eq (box17503_1_gram483_run32_eq))))

def box17503_1_gram483 : Tree 11 := .close 33 0x312021a9927697a491a47251a94191a85198a98591a475a195a85198a985954354a153a85198954354a1a371519871a4954374a154a193817451a94153a891a851a8
private theorem box17503_1_gram483_checked : box17503_1_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram481_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram483_run (by decide +kernel)

def box17503_1_gram481 : Tree 11 := .split 6 0x54a1438151a875a184a1a371 8 10 (-130282393000512) box17503_1_gram482 box17503_1_gram483
private theorem box17503_1_gram481_checked : box17503_1_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram480_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram481_run box17503_1_gram481_left_eq box17503_1_gram481_right_eq box17503_1_gram482_checked box17503_1_gram483_checked

private def box17503_1_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram480_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a891a451a4748387a184a140a1a381a081))).map Grid.toRows)
private def box17503_1_gram484_run0 : Option (Grid 11) := box17503_1_gram484_run0Rows.map Grid.ofRows
private theorem box17503_1_gram484_run0_eq : (box17503_1_gram480_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a891a451a4748387a184a140a1a381a081)) = box17503_1_gram484_run0 := by decide +kernel

private def box17503_1_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a8))).map Grid.toRows)
private def box17503_1_gram484_run8 : Option (Grid 11) := box17503_1_gram484_run8Rows.map Grid.ofRows
private theorem box17503_1_gram484_run8_eq : (box17503_1_gram484_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a8)) = box17503_1_gram484_run8 := by decide +kernel

private def box17503_1_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a1))).map Grid.toRows)
private def box17503_1_gram484_run16 : Option (Grid 11) := box17503_1_gram484_run16Rows.map Grid.ofRows
private theorem box17503_1_gram484_run16_eq : (box17503_1_gram484_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a1)) = box17503_1_gram484_run16 := by decide +kernel

private def box17503_1_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run16.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a9))).map Grid.toRows)
private def box17503_1_gram484_run24 : Option (Grid 11) := box17503_1_gram484_run24Rows.map Grid.ofRows
private theorem box17503_1_gram484_run24_eq : (box17503_1_gram484_run16.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a9)) = box17503_1_gram484_run24 := by decide +kernel

private def box17503_1_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run24.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198))).map Grid.toRows)
private def box17503_1_gram484_run32 : Option (Grid 11) := box17503_1_gram484_run32Rows.map Grid.ofRows
private theorem box17503_1_gram484_run32_eq : (box17503_1_gram484_run24.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198)) = box17503_1_gram484_run32 := by decide +kernel

private def box17503_1_gram484_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run32.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a6979076))).map Grid.toRows)
private def box17503_1_gram484_run40 : Option (Grid 11) := box17503_1_gram484_run40Rows.map Grid.ofRows
private theorem box17503_1_gram484_run40_eq : (box17503_1_gram484_run32.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a190a1a671657161205098a6979076)) = box17503_1_gram484_run40 := by decide +kernel

private def box17503_1_gram484_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram484_run40.bind (run row17503Orientation.signs 5 0x10a7a096709690766052))).map Grid.toRows)
private def box17503_1_gram484_run48 : Option (Grid 11) := box17503_1_gram484_run48Rows.map Grid.ofRows
private theorem box17503_1_gram484_run48_eq : (box17503_1_gram484_run40.bind (run row17503Orientation.signs 5 0x10a7a096709690766052)) = box17503_1_gram484_run48 := by decide +kernel

private theorem box17503_1_gram484_run : box17503_1_gram480_right.bind (run row17503Orientation.signs 53 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a891a451a4748387a184a140a1a381a081) = box17503_1_gram484_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a891a451a4748387a184a140a1a381a081 box17503_1_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a8 box17503_1_gram484_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a1 box17503_1_gram484_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a9 box17503_1_gram484_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198 box17503_1_gram484_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x10a7a09670969076605297a190a1a671657161205098a6979076 box17503_1_gram484_run40_eq (box17503_1_gram484_run48_eq))))))

def box17503_1_gram484 : Tree 11 := .close 53 0x10a7a09670969076605297a190a1a671657161205098a697907691a4605297a175a16571a94191a85198a9856194504375a154a170a1403164a995a853a8519871a4954374a154a190a193814381a9419031a31053a891a851a891a451a4748387a184a140a1a381a081
private theorem box17503_1_gram484_checked : box17503_1_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram480_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram484_run (by decide +kernel)

def box17503_1_gram480 : Tree 11 := .split 5 0x438175a851a884a18431 1 10 (104364364575780) box17503_1_gram481 box17503_1_gram484
private theorem box17503_1_gram480_checked : box17503_1_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram466_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram480_run box17503_1_gram480_left_eq box17503_1_gram480_right_eq box17503_1_gram481_checked box17503_1_gram484_checked

def box17503_1_gram466 : Tree 11 := .split 2 0x82a5a285 1 8 (170019590148610) box17503_1_gram467 box17503_1_gram480
theorem box17503_1_gram466_checked : box17503_1_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram465_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram466_run box17503_1_gram466_left_eq box17503_1_gram466_right_eq box17503_1_gram467_checked box17503_1_gram480_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
