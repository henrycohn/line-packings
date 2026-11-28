module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1397_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1415_run0 : Option (Grid 11) := box17503_12_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1415_run0_eq : (box17503_12_gram1397_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1415_run0 := by decide +kernel

private theorem box17503_12_gram1415_run : box17503_12_gram1397_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1415_run0 :=
  box17503_12_gram1415_run0_eq

private def box17503_12_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1415_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1415_left : Option (Grid 11) := box17503_12_gram1415_leftRows.map Grid.ofRows
private theorem box17503_12_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1415_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram1415_left := by decide +kernel

private def box17503_12_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1415_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1415_right : Option (Grid 11) := box17503_12_gram1415_rightRows.map Grid.ofRows
private theorem box17503_12_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1415_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram1415_right := by decide +kernel

private def box17503_12_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1415_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram1416_run0 : Option (Grid 11) := box17503_12_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1416_run0_eq : (box17503_12_gram1415_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram1416_run0 := by decide +kernel

private theorem box17503_12_gram1416_run : box17503_12_gram1415_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram1416_run0 :=
  box17503_12_gram1416_run0_eq

private def box17503_12_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1416_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1416_left : Option (Grid 11) := box17503_12_gram1416_leftRows.map Grid.ofRows
private theorem box17503_12_gram1416_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1416_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1416_left := by decide +kernel

private def box17503_12_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1416_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1416_right : Option (Grid 11) := box17503_12_gram1416_rightRows.map Grid.ofRows
private theorem box17503_12_gram1416_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1416_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1416_right := by decide +kernel

private def box17503_12_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1416_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a251a94151a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram1417_run0 : Option (Grid 11) := box17503_12_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1417_run0_eq : (box17503_12_gram1416_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a251a94151a8918484a1a0818031)) = box17503_12_gram1417_run0 := by decide +kernel

private def box17503_12_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1417_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381))).map Grid.toRows)
private def box17503_12_gram1417_run8 : Option (Grid 11) := box17503_12_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1417_run8_eq : (box17503_12_gram1417_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381)) = box17503_12_gram1417_run8 := by decide +kernel

private def box17503_12_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1417_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1417_run16 : Option (Grid 11) := box17503_12_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1417_run16_eq : (box17503_12_gram1417_run8.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_12_gram1417_run16 := by decide +kernel

private theorem box17503_12_gram1417_run : box17503_12_gram1416_left.bind (run row17503Orientation.signs 23 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a251a94151a8918484a1a0818031) = box17503_12_gram1417_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a251a94151a8918484a1a0818031 box17503_12_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a09381 box17503_12_gram1417_run8_eq (box17503_12_gram1417_run16_eq))

private def box17503_12_gram1417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1417_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1417_left : Option (Grid 11) := box17503_12_gram1417_leftRows.map Grid.ofRows
private theorem box17503_12_gram1417_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1417_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1417_left := by decide +kernel

private def box17503_12_gram1417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1417_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1417_right : Option (Grid 11) := box17503_12_gram1417_rightRows.map Grid.ofRows
private theorem box17503_12_gram1417_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1417_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1417_right := by decide +kernel

private def box17503_12_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1417_left.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a851a89184a94375a184a154a1a381a081))).map Grid.toRows)
private def box17503_12_gram1418_run0 : Option (Grid 11) := box17503_12_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1418_run0_eq : (box17503_12_gram1417_left.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a851a89184a94375a184a154a1a381a081)) = box17503_12_gram1418_run0 := by decide +kernel

private def box17503_12_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1418_run0.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a8))).map Grid.toRows)
private def box17503_12_gram1418_run8 : Option (Grid 11) := box17503_12_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1418_run8_eq : (box17503_12_gram1418_run0.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a8)) = box17503_12_gram1418_run8 := by decide +kernel

private def box17503_12_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1418_run8.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a9439543))).map Grid.toRows)
private def box17503_12_gram1418_run16 : Option (Grid 11) := box17503_12_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1418_run16_eq : (box17503_12_gram1418_run8.bind (run row17503Orientation.signs 8 0x439242a121a0321021a993a89276a2859285a9439543)) = box17503_12_gram1418_run16 := by decide +kernel

private def box17503_12_gram1418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1418_run16.bind (run row17503Orientation.signs 3 0x439242a121a0))).map Grid.toRows)
private def box17503_12_gram1418_run24 : Option (Grid 11) := box17503_12_gram1418_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1418_run24_eq : (box17503_12_gram1418_run16.bind (run row17503Orientation.signs 3 0x439242a121a0)) = box17503_12_gram1418_run24 := by decide +kernel

private theorem box17503_12_gram1418_run : box17503_12_gram1417_left.bind (run row17503Orientation.signs 27 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a851a89184a94375a184a154a1a381a081) = box17503_12_gram1418_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a851a89184a94375a184a154a1a381a081 box17503_12_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a8 box17503_12_gram1418_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x439242a121a0321021a993a89276a2859285a9439543 box17503_12_gram1418_run16_eq (box17503_12_gram1418_run24_eq)))

def box17503_12_gram1418 : Tree 11 := .close 27 0x439242a121a0321021a993a89276a2859285a943954397a143817251425182a021a093a853a851a89184a94375a184a154a1a381a081
private theorem box17503_12_gram1418_checked : box17503_12_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1417_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1418_run (by decide +kernel)

private def box17503_12_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1417_right.bind (run row17503Orientation.signs 8 0x93a8a943954375a154a1438193a853a851a8a94384a1a381))).map Grid.toRows)
private def box17503_12_gram1419_run0 : Option (Grid 11) := box17503_12_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1419_run0_eq : (box17503_12_gram1417_right.bind (run row17503Orientation.signs 8 0x93a8a943954375a154a1438193a853a851a8a94384a1a381)) = box17503_12_gram1419_run0 := by decide +kernel

private def box17503_12_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1419_run0.bind (run row17503Orientation.signs 4 0x93a8a943954375a1))).map Grid.toRows)
private def box17503_12_gram1419_run8 : Option (Grid 11) := box17503_12_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1419_run8_eq : (box17503_12_gram1419_run0.bind (run row17503Orientation.signs 4 0x93a8a943954375a1)) = box17503_12_gram1419_run8 := by decide +kernel

private theorem box17503_12_gram1419_run : box17503_12_gram1417_right.bind (run row17503Orientation.signs 12 0x93a8a943954375a154a1438193a853a851a8a94384a1a381) = box17503_12_gram1419_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a943954375a154a1438193a853a851a8a94384a1a381 box17503_12_gram1419_run0_eq (box17503_12_gram1419_run8_eq)

private def box17503_12_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1419_run8 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1419_left : Option (Grid 11) := box17503_12_gram1419_leftRows.map Grid.ofRows
private theorem box17503_12_gram1419_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1419_run8 0 0 8 10 (-69320980166925) false = box17503_12_gram1419_left := by decide +kernel

private def box17503_12_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1419_run8 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1419_right : Option (Grid 11) := box17503_12_gram1419_rightRows.map Grid.ofRows
private theorem box17503_12_gram1419_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1419_run8 0 0 8 10 (-69320980166925) true = box17503_12_gram1419_right := by decide +kernel

private def box17503_12_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1419_left.bind (run row17503Orientation.signs 8 0x82a982a772969276829592a1a251725121a097a895a891a851a8a285918487a3a94387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1420_run0 : Option (Grid 11) := box17503_12_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1420_run0_eq : (box17503_12_gram1419_left.bind (run row17503Orientation.signs 8 0x82a982a772969276829592a1a251725121a097a895a891a851a8a285918487a3a94387a184a1a381a081)) = box17503_12_gram1420_run0 := by decide +kernel

private def box17503_12_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1420_run0.bind (run row17503Orientation.signs 8 0x82a982a772969276829592a1a251725121a097a895a891a851a8))).map Grid.toRows)
private def box17503_12_gram1420_run8 : Option (Grid 11) := box17503_12_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1420_run8_eq : (box17503_12_gram1420_run0.bind (run row17503Orientation.signs 8 0x82a982a772969276829592a1a251725121a097a895a891a851a8)) = box17503_12_gram1420_run8 := by decide +kernel

private def box17503_12_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1420_run8.bind (run row17503Orientation.signs 5 0x82a982a7729692768295))).map Grid.toRows)
private def box17503_12_gram1420_run16 : Option (Grid 11) := box17503_12_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1420_run16_eq : (box17503_12_gram1420_run8.bind (run row17503Orientation.signs 5 0x82a982a7729692768295)) = box17503_12_gram1420_run16 := by decide +kernel

private theorem box17503_12_gram1420_run : box17503_12_gram1419_left.bind (run row17503Orientation.signs 21 0x82a982a772969276829592a1a251725121a097a895a891a851a8a285918487a3a94387a184a1a381a081) = box17503_12_gram1420_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a982a772969276829592a1a251725121a097a895a891a851a8a285918487a3a94387a184a1a381a081 box17503_12_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a982a772969276829592a1a251725121a097a895a891a851a8 box17503_12_gram1420_run8_eq (box17503_12_gram1420_run16_eq))

def box17503_12_gram1420 : Tree 11 := .close 21 0x82a982a772969276829592a1a251725121a097a895a891a851a8a285918487a3a94387a184a1a381a081
private theorem box17503_12_gram1420_checked : box17503_12_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1419_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1420_run (by decide +kernel)

private def box17503_12_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1419_right.bind (run row17503Orientation.signs 8 0x92769285725182a021a097a895a851a887a3a943a381a081))).map Grid.toRows)
private def box17503_12_gram1421_run0 : Option (Grid 11) := box17503_12_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1421_run0_eq : (box17503_12_gram1419_right.bind (run row17503Orientation.signs 8 0x92769285725182a021a097a895a851a887a3a943a381a081)) = box17503_12_gram1421_run0 := by decide +kernel

private def box17503_12_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1421_run0.bind (run row17503Orientation.signs 4 0x92769285725182a0))).map Grid.toRows)
private def box17503_12_gram1421_run8 : Option (Grid 11) := box17503_12_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1421_run8_eq : (box17503_12_gram1421_run0.bind (run row17503Orientation.signs 4 0x92769285725182a0)) = box17503_12_gram1421_run8 := by decide +kernel

private theorem box17503_12_gram1421_run : box17503_12_gram1419_right.bind (run row17503Orientation.signs 12 0x92769285725182a021a097a895a851a887a3a943a381a081) = box17503_12_gram1421_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x92769285725182a021a097a895a851a887a3a943a381a081 box17503_12_gram1421_run0_eq (box17503_12_gram1421_run8_eq)

def box17503_12_gram1421 : Tree 11 := .close 12 0x92769285725182a021a097a895a851a887a3a943a381a081
private theorem box17503_12_gram1421_checked : box17503_12_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1419_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1421_run (by decide +kernel)

def box17503_12_gram1419 : Tree 11 := .split 12 0x93a8a943954375a154a1438193a853a851a8a94384a1a381 8 10 (-69320980166925) box17503_12_gram1420 box17503_12_gram1421
private theorem box17503_12_gram1419_checked : box17503_12_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1417_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1419_run box17503_12_gram1419_left_eq box17503_12_gram1419_right_eq box17503_12_gram1420_checked box17503_12_gram1421_checked

def box17503_12_gram1417 : Tree 11 := .split 23 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a251a94151a8918484a1a0818031 1 10 (119029551451253) box17503_12_gram1418 box17503_12_gram1419
private theorem box17503_12_gram1417_checked : box17503_12_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1416_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1417_run box17503_12_gram1417_left_eq box17503_12_gram1417_right_eq box17503_12_gram1418_checked box17503_12_gram1419_checked

private def box17503_12_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1416_right.bind (run row17503Orientation.signs 8 0x954354a14381903153a851a8a08387a184a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1422_run0 : Option (Grid 11) := box17503_12_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1422_run0_eq : (box17503_12_gram1416_right.bind (run row17503Orientation.signs 8 0x954354a14381903153a851a8a08387a184a1a38193818031)) = box17503_12_gram1422_run0 := by decide +kernel

private def box17503_12_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1422_run0.bind (run row17503Orientation.signs 4 0x954354a143819031))).map Grid.toRows)
private def box17503_12_gram1422_run8 : Option (Grid 11) := box17503_12_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1422_run8_eq : (box17503_12_gram1422_run0.bind (run row17503Orientation.signs 4 0x954354a143819031)) = box17503_12_gram1422_run8 := by decide +kernel

private theorem box17503_12_gram1422_run : box17503_12_gram1416_right.bind (run row17503Orientation.signs 12 0x954354a14381903153a851a8a08387a184a1a38193818031) = box17503_12_gram1422_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a14381903153a851a8a08387a184a1a38193818031 box17503_12_gram1422_run0_eq (box17503_12_gram1422_run8_eq)

private def box17503_12_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1422_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1422_left : Option (Grid 11) := box17503_12_gram1422_leftRows.map Grid.ofRows
private theorem box17503_12_gram1422_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1422_run8 0 0 1 10 (119029551451253) false = box17503_12_gram1422_left := by decide +kernel

private def box17503_12_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1422_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1422_right : Option (Grid 11) := box17503_12_gram1422_rightRows.map Grid.ofRows
private theorem box17503_12_gram1422_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1422_run8 0 0 1 10 (119029551451253) true = box17503_12_gram1422_right := by decide +kernel

private def box17503_12_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1422_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a14381a251215051a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1423_run0 : Option (Grid 11) := box17503_12_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1423_run0_eq : (box17503_12_gram1422_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a14381a251215051a850a884a1a381a081a941)) = box17503_12_gram1423_run0 := by decide +kernel

private def box17503_12_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1423_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a14381))).map Grid.toRows)
private def box17503_12_gram1423_run8 : Option (Grid 11) := box17503_12_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1423_run8_eq : (box17503_12_gram1423_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a94375a14381)) = box17503_12_gram1423_run8 := by decide +kernel

private def box17503_12_gram1423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1423_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_12_gram1423_run16 : Option (Grid 11) := box17503_12_gram1423_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1423_run16_eq : (box17503_12_gram1423_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_12_gram1423_run16 := by decide +kernel

private theorem box17503_12_gram1423_run : box17503_12_gram1422_left.bind (run row17503Orientation.signs 18 0xa25121a093a8a943a25121a093a8a94375a14381a251215051a850a884a1a381a081a941) = box17503_12_gram1423_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a093a8a943a25121a093a8a94375a14381a251215051a850a884a1a381a081a941 box17503_12_gram1423_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a093a8a943a25121a093a8a94375a14381 box17503_12_gram1423_run8_eq (box17503_12_gram1423_run16_eq))

private def box17503_12_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1423_run16 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1423_left : Option (Grid 11) := box17503_12_gram1423_leftRows.map Grid.ofRows
private theorem box17503_12_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1423_run16 0 0 8 10 (-69320980166925) false = box17503_12_gram1423_left := by decide +kernel

private def box17503_12_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1423_run16 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1423_right : Option (Grid 11) := box17503_12_gram1423_rightRows.map Grid.ofRows
private theorem box17503_12_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1423_run16 0 0 8 10 (-69320980166925) true = box17503_12_gram1423_right := by decide +kernel

private def box17503_12_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1423_left.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a891a851a8918487a3a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1424_run0 : Option (Grid 11) := box17503_12_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1424_run0_eq : (box17503_12_gram1423_left.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a891a851a8918487a3a94384a1a381a081)) = box17503_12_gram1424_run0 := by decide +kernel

private def box17503_12_gram1424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1424_run0.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a8))).map Grid.toRows)
private def box17503_12_gram1424_run8 : Option (Grid 11) := box17503_12_gram1424_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1424_run8_eq : (box17503_12_gram1424_run0.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a8)) = box17503_12_gram1424_run8 := by decide +kernel

private def box17503_12_gram1424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1424_run8.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a943))).map Grid.toRows)
private def box17503_12_gram1424_run16 : Option (Grid 11) := box17503_12_gram1424_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1424_run16_eq : (box17503_12_gram1424_run8.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a943)) = box17503_12_gram1424_run16 := by decide +kernel

private def box17503_12_gram1424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1424_run16.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a58295))).map Grid.toRows)
private def box17503_12_gram1424_run24 : Option (Grid 11) := box17503_12_gram1424_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1424_run24_eq : (box17503_12_gram1424_run16.bind (run row17503Orientation.signs 8 0x321021a4325442939243321093a84298927682a58295)) = box17503_12_gram1424_run24 := by decide +kernel

private def box17503_12_gram1424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1424_run24.bind (run row17503Orientation.signs 3 0x321021a43254))).map Grid.toRows)
private def box17503_12_gram1424_run32 : Option (Grid 11) := box17503_12_gram1424_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1424_run32_eq : (box17503_12_gram1424_run24.bind (run row17503Orientation.signs 3 0x321021a43254)) = box17503_12_gram1424_run32 := by decide +kernel

private theorem box17503_12_gram1424_run : box17503_12_gram1423_left.bind (run row17503Orientation.signs 35 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a891a851a8918487a3a94384a1a381a081) = box17503_12_gram1424_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a891a851a8918487a3a94384a1a381a081 box17503_12_gram1424_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a8 box17503_12_gram1424_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a943 box17503_12_gram1424_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a4325442939243321093a84298927682a58295 box17503_12_gram1424_run24_eq (box17503_12_gram1424_run32_eq))))

def box17503_12_gram1424 : Tree 11 := .close 35 0x321021a4325442939243321093a84298927682a5829592a1a2517251425121a097a895a8a94387a175a154a14381a25121a093a853a891a851a8918487a3a94384a1a381a081
private theorem box17503_12_gram1424_checked : box17503_12_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1423_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1424_run (by decide +kernel)

private def box17503_12_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1423_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8918487a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1425_run0 : Option (Grid 11) := box17503_12_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1425_run0_eq : (box17503_12_gram1423_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8918487a3a94384a1a381a081a25121a0)) = box17503_12_gram1425_run0 := by decide +kernel

private def box17503_12_gram1425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1425_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8))).map Grid.toRows)
private def box17503_12_gram1425_run8 : Option (Grid 11) := box17503_12_gram1425_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1425_run8_eq : (box17503_12_gram1425_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8)) = box17503_12_gram1425_run8 := by decide +kernel

private def box17503_12_gram1425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1425_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a251))).map Grid.toRows)
private def box17503_12_gram1425_run16 : Option (Grid 11) := box17503_12_gram1425_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1425_run16_eq : (box17503_12_gram1425_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a251)) = box17503_12_gram1425_run16 := by decide +kernel

private def box17503_12_gram1425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1425_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a842989276))).map Grid.toRows)
private def box17503_12_gram1425_run24 : Option (Grid 11) := box17503_12_gram1425_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1425_run24_eq : (box17503_12_gram1425_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121a0321093a842989276)) = box17503_12_gram1425_run24 := by decide +kernel

private def box17503_12_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1425_run24.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_12_gram1425_run32 : Option (Grid 11) := box17503_12_gram1425_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1425_run32_eq : (box17503_12_gram1425_run24.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_12_gram1425_run32 := by decide +kernel

private theorem box17503_12_gram1425_run : box17503_12_gram1423_right.bind (run row17503Orientation.signs 35 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8918487a3a94384a1a381a081a25121a0) = box17503_12_gram1425_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8918487a3a94384a1a381a081a25121a0 box17503_12_gram1425_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8 box17503_12_gram1425_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a251 box17503_12_gram1425_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032542154429392a1a25121a0321093a842989276 box17503_12_gram1425_run24_eq (box17503_12_gram1425_run32_eq))))

def box17503_12_gram1425 : Tree 11 := .close 35 0x321032542154429392a1a25121a0321093a84298927682a58295a943954354a192a14381a2517251425121a097a893a853a891a851a8918487a3a94384a1a381a081a25121a0
private theorem box17503_12_gram1425_checked : box17503_12_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1423_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1425_run (by decide +kernel)

def box17503_12_gram1423 : Tree 11 := .split 18 0xa25121a093a8a943a25121a093a8a94375a14381a251215051a850a884a1a381a081a941 8 10 (-69320980166925) box17503_12_gram1424 box17503_12_gram1425
private theorem box17503_12_gram1423_checked : box17503_12_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1422_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1423_run box17503_12_gram1423_left_eq box17503_12_gram1423_right_eq box17503_12_gram1424_checked box17503_12_gram1425_checked

private def box17503_12_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1422_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a854a14381a251a94191a851a891a484a1a381a081))).map Grid.toRows)
private def box17503_12_gram1426_run0 : Option (Grid 11) := box17503_12_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1426_run0_eq : (box17503_12_gram1422_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a854a14381a251a94191a851a891a484a1a381a081)) = box17503_12_gram1426_run0 := by decide +kernel

private def box17503_12_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1426_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a854a14381))).map Grid.toRows)
private def box17503_12_gram1426_run8 : Option (Grid 11) := box17503_12_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1426_run8_eq : (box17503_12_gram1426_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a854a14381)) = box17503_12_gram1426_run8 := by decide +kernel

private def box17503_12_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1426_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram1426_run16 : Option (Grid 11) := box17503_12_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1426_run16_eq : (box17503_12_gram1426_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram1426_run16 := by decide +kernel

private theorem box17503_12_gram1426_run : box17503_12_gram1422_right.bind (run row17503Orientation.signs 17 0xa25121a0a25121a0a25121a093a854a14381a251a94191a851a891a484a1a381a081) = box17503_12_gram1426_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a093a854a14381a251a94191a851a891a484a1a381a081 box17503_12_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a093a854a14381 box17503_12_gram1426_run8_eq (box17503_12_gram1426_run16_eq))

private def box17503_12_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1426_run16 0 0 8 10 (-69320980166925) false).map Grid.toRows)
private def box17503_12_gram1426_left : Option (Grid 11) := box17503_12_gram1426_leftRows.map Grid.ofRows
private theorem box17503_12_gram1426_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1426_run16 0 0 8 10 (-69320980166925) false = box17503_12_gram1426_left := by decide +kernel

private def box17503_12_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1426_run16 0 0 8 10 (-69320980166925) true).map Grid.toRows)
private def box17503_12_gram1426_right : Option (Grid 11) := box17503_12_gram1426_rightRows.map Grid.ofRows
private theorem box17503_12_gram1426_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1426_run16 0 0 8 10 (-69320980166925) true = box17503_12_gram1426_right := by decide +kernel

private def box17503_12_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1426_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_12_gram1427_run0 : Option (Grid 11) := box17503_12_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run0_eq : (box17503_12_gram1426_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a850a8a943a381a081)) = box17503_12_gram1427_run0 := by decide +kernel

private def box17503_12_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a0))).map Grid.toRows)
private def box17503_12_gram1427_run8 : Option (Grid 11) := box17503_12_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run8_eq : (box17503_12_gram1427_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a0)) = box17503_12_gram1427_run8 := by decide +kernel

private def box17503_12_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a8))).map Grid.toRows)
private def box17503_12_gram1427_run16 : Option (Grid 11) := box17503_12_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run16_eq : (box17503_12_gram1427_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a8)) = box17503_12_gram1427_run16 := by decide +kernel

private def box17503_12_gram1427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a0))).map Grid.toRows)
private def box17503_12_gram1427_run24 : Option (Grid 11) := box17503_12_gram1427_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run24_eq : (box17503_12_gram1427_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a0)) = box17503_12_gram1427_run24 := by decide +kernel

private def box17503_12_gram1427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a5))).map Grid.toRows)
private def box17503_12_gram1427_run32 : Option (Grid 11) := box17503_12_gram1427_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run32_eq : (box17503_12_gram1427_run24.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a5)) = box17503_12_gram1427_run32 := by decide +kernel

private def box17503_12_gram1427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130))).map Grid.toRows)
private def box17503_12_gram1427_run40 : Option (Grid 11) := box17503_12_gram1427_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run40_eq : (box17503_12_gram1427_run32.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130)) = box17503_12_gram1427_run40 := by decide +kernel

private def box17503_12_gram1427_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a251213042103210))).map Grid.toRows)
private def box17503_12_gram1427_run48 : Option (Grid 11) := box17503_12_gram1427_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run48_eq : (box17503_12_gram1427_run40.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a251213042103210)) = box17503_12_gram1427_run48 := by decide +kernel

private def box17503_12_gram1427_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1427_run48.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram1427_run56 : Option (Grid 11) := box17503_12_gram1427_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1427_run56_eq : (box17503_12_gram1427_run48.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram1427_run56 := by decide +kernel

private theorem box17503_12_gram1427_run : box17503_12_gram1426_left.bind (run row17503Orientation.signs 57 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a850a8a943a381a081) = box17503_12_gram1427_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a850a8a943a381a081 box17503_12_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a0 box17503_12_gram1427_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a8 box17503_12_gram1427_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a0 box17503_12_gram1427_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a5 box17503_12_gram1427_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130 box17503_12_gram1427_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43254429392a1a251213042103210 box17503_12_gram1427_run48_eq (box17503_12_gram1427_run56_eq)))))))

def box17503_12_gram1427 : Tree 11 := .close 57 0x321021a43254429392a1a25121304210321032a8409882a5905292a1a25150212130321032a882a5a2512130321032a882a58295a25121a095a8a285a943a25121a093a88295a285a9434351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a850a8a943a381a081
private theorem box17503_12_gram1427_checked : box17503_12_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1426_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1427_run (by decide +kernel)

private def box17503_12_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1426_right.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1428_run0 : Option (Grid 11) := box17503_12_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run0_eq : (box17503_12_gram1426_right.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081a25121a0)) = box17503_12_gram1428_run0 := by decide +kernel

private def box17503_12_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run0.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a8))).map Grid.toRows)
private def box17503_12_gram1428_run8 : Option (Grid 11) := box17503_12_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run8_eq : (box17503_12_gram1428_run0.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a8)) = box17503_12_gram1428_run8 := by decide +kernel

private def box17503_12_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run8.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a943))).map Grid.toRows)
private def box17503_12_gram1428_run16 : Option (Grid 11) := box17503_12_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run16_eq : (box17503_12_gram1428_run8.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a943)) = box17503_12_gram1428_run16 := by decide +kernel

private def box17503_12_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run16.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295))).map Grid.toRows)
private def box17503_12_gram1428_run24 : Option (Grid 11) := box17503_12_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run24_eq : (box17503_12_gram1428_run16.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295)) = box17503_12_gram1428_run24 := by decide +kernel

private def box17503_12_gram1428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run24.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943))).map Grid.toRows)
private def box17503_12_gram1428_run32 : Option (Grid 11) := box17503_12_gram1428_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run32_eq : (box17503_12_gram1428_run24.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943)) = box17503_12_gram1428_run32 := by decide +kernel

private def box17503_12_gram1428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run32.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041))).map Grid.toRows)
private def box17503_12_gram1428_run40 : Option (Grid 11) := box17503_12_gram1428_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run40_eq : (box17503_12_gram1428_run32.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041)) = box17503_12_gram1428_run40 := by decide +kernel

private def box17503_12_gram1428_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run40.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a84098))).map Grid.toRows)
private def box17503_12_gram1428_run48 : Option (Grid 11) := box17503_12_gram1428_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run48_eq : (box17503_12_gram1428_run40.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a84098)) = box17503_12_gram1428_run48 := by decide +kernel

private def box17503_12_gram1428_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run48.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381))).map Grid.toRows)
private def box17503_12_gram1428_run56 : Option (Grid 11) := box17503_12_gram1428_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run56_eq : (box17503_12_gram1428_run48.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381)) = box17503_12_gram1428_run56 := by decide +kernel

private def box17503_12_gram1428_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run56.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a8))).map Grid.toRows)
private def box17503_12_gram1428_run64 : Option (Grid 11) := box17503_12_gram1428_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run64_eq : (box17503_12_gram1428_run56.bind (run row17503Orientation.signs 8 0xa21021a4429392a14381a251a04121a0849091304210321093a8)) = box17503_12_gram1428_run64 := by decide +kernel

private def box17503_12_gram1428_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1428_run64.bind (run row17503Orientation.signs 5 0xa21021a4429392a14381))).map Grid.toRows)
private def box17503_12_gram1428_run72 : Option (Grid 11) := box17503_12_gram1428_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1428_run72_eq : (box17503_12_gram1428_run64.bind (run row17503Orientation.signs 5 0xa21021a4429392a14381)) = box17503_12_gram1428_run72 := by decide +kernel

private theorem box17503_12_gram1428_run : box17503_12_gram1426_right.bind (run row17503Orientation.signs 77 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081a25121a0) = box17503_12_gram1428_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081a25121a0 box17503_12_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 61 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a8 box17503_12_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 53 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a943 box17503_12_gram1428_run16_eq (run_from_eq row17503Orientation.signs 8 45 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295 box17503_12_gram1428_run24_eq (run_from_eq row17503Orientation.signs 8 37 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943 box17503_12_gram1428_run32_eq (run_from_eq row17503Orientation.signs 8 29 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041 box17503_12_gram1428_run40_eq (run_from_eq row17503Orientation.signs 8 21 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a84098 box17503_12_gram1428_run48_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381 box17503_12_gram1428_run56_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a4429392a14381a251a04121a0849091304210321093a8 box17503_12_gram1428_run64_eq (box17503_12_gram1428_run72_eq)))))))))

def box17503_12_gram1428 : Tree 11 := .close 77 0xa21021a4429392a14381a251a04121a0849091304210321093a832a8409882a5a285a943905292a14381a251a041502121a08490913050a840988295a285a9439043905292a1a251a041502121a095a893a840988295a285a943905292a1a251502121a095a893a88295a285a943a25121a095a893a88295a94392a14381a25121a095a893a891a851a850a8a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1428_checked : box17503_12_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1426_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1428_run (by decide +kernel)

def box17503_12_gram1426 : Tree 11 := .split 17 0xa25121a0a25121a0a25121a093a854a14381a251a94191a851a891a484a1a381a081 8 10 (-69320980166925) box17503_12_gram1427 box17503_12_gram1428
private theorem box17503_12_gram1426_checked : box17503_12_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1422_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1426_run box17503_12_gram1426_left_eq box17503_12_gram1426_right_eq box17503_12_gram1427_checked box17503_12_gram1428_checked

def box17503_12_gram1422 : Tree 11 := .split 12 0x954354a14381903153a851a8a08387a184a1a38193818031 1 10 (119029551451253) box17503_12_gram1423 box17503_12_gram1426
private theorem box17503_12_gram1422_checked : box17503_12_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1416_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1422_run box17503_12_gram1422_left_eq box17503_12_gram1422_right_eq box17503_12_gram1423_checked box17503_12_gram1426_checked

def box17503_12_gram1416 : Tree 11 := .split 1 0x91a8 1 8 (187740317091245) box17503_12_gram1417 box17503_12_gram1422
private theorem box17503_12_gram1416_checked : box17503_12_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1415_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1416_run box17503_12_gram1416_left_eq box17503_12_gram1416_right_eq box17503_12_gram1417_checked box17503_12_gram1422_checked

private def box17503_12_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1415_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram1429_run0 : Option (Grid 11) := box17503_12_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1429_run0_eq : (box17503_12_gram1415_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram1429_run0 := by decide +kernel

private theorem box17503_12_gram1429_run : box17503_12_gram1415_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram1429_run0 :=
  box17503_12_gram1429_run0_eq

private def box17503_12_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1429_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1429_left : Option (Grid 11) := box17503_12_gram1429_leftRows.map Grid.ofRows
private theorem box17503_12_gram1429_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1429_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1429_left := by decide +kernel

private def box17503_12_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1429_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1429_right : Option (Grid 11) := box17503_12_gram1429_rightRows.map Grid.ofRows
private theorem box17503_12_gram1429_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1429_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1429_right := by decide +kernel

private def box17503_12_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1429_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251903151a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1430_run0 : Option (Grid 11) := box17503_12_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1430_run0_eq : (box17503_12_gram1429_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251903151a8918484a1a3819381a0818031)) = box17503_12_gram1430_run0 := by decide +kernel

private def box17503_12_gram1430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1430_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251))).map Grid.toRows)
private def box17503_12_gram1430_run8 : Option (Grid 11) := box17503_12_gram1430_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1430_run8_eq : (box17503_12_gram1430_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251)) = box17503_12_gram1430_run8 := by decide +kernel

private def box17503_12_gram1430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1430_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941))).map Grid.toRows)
private def box17503_12_gram1430_run16 : Option (Grid 11) := box17503_12_gram1430_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1430_run16_eq : (box17503_12_gram1430_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a941)) = box17503_12_gram1430_run16 := by decide +kernel

private def box17503_12_gram1430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1430_run16.bind (run row17503Orientation.signs 4 0xa285918382a093a8))).map Grid.toRows)
private def box17503_12_gram1430_run24 : Option (Grid 11) := box17503_12_gram1430_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1430_run24_eq : (box17503_12_gram1430_run16.bind (run row17503Orientation.signs 4 0xa285918382a093a8)) = box17503_12_gram1430_run24 := by decide +kernel

private theorem box17503_12_gram1430_run : box17503_12_gram1429_left.bind (run row17503Orientation.signs 28 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251903151a8918484a1a3819381a0818031) = box17503_12_gram1430_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251903151a8918484a1a3819381a0818031 box17503_12_gram1430_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251 box17503_12_gram1430_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa285918382a093a8a285a94182a0a285918382a093a8a941 box17503_12_gram1430_run16_eq (box17503_12_gram1430_run24_eq)))

private def box17503_12_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1430_run24 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1430_left : Option (Grid 11) := box17503_12_gram1430_leftRows.map Grid.ofRows
private theorem box17503_12_gram1430_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1430_run24 0 0 1 10 (119029551451253) false = box17503_12_gram1430_left := by decide +kernel

private def box17503_12_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1430_run24 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1430_right : Option (Grid 11) := box17503_12_gram1430_rightRows.map Grid.ofRows
private theorem box17503_12_gram1430_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1430_run24 0 0 1 10 (119029551451253) true = box17503_12_gram1430_right := by decide +kernel

private def box17503_12_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1430_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a193814381a94182a053a851a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram1431_run0 : Option (Grid 11) := box17503_12_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1431_run0_eq : (box17503_12_gram1430_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a193814381a94182a053a851a8918484a1a081)) = box17503_12_gram1431_run0 := by decide +kernel

private def box17503_12_gram1431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1431_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a19381))).map Grid.toRows)
private def box17503_12_gram1431_run8 : Option (Grid 11) := box17503_12_gram1431_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1431_run8_eq : (box17503_12_gram1431_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a19381)) = box17503_12_gram1431_run8 := by decide +kernel

private def box17503_12_gram1431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1431_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296))).map Grid.toRows)
private def box17503_12_gram1431_run16 : Option (Grid 11) := box17503_12_gram1431_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1431_run16_eq : (box17503_12_gram1431_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976297a1725182a021a07296)) = box17503_12_gram1431_run16 := by decide +kernel

private def box17503_12_gram1431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1431_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_12_gram1431_run24 : Option (Grid 11) := box17503_12_gram1431_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1431_run24_eq : (box17503_12_gram1431_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_12_gram1431_run24 := by decide +kernel

private theorem box17503_12_gram1431_run : box17503_12_gram1430_left.bind (run row17503Orientation.signs 28 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a193814381a94182a053a851a8918484a1a081) = box17503_12_gram1431_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a193814381a94182a053a851a8918484a1a081 box17503_12_gram1431_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a19381 box17503_12_gram1431_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a2859285976297a1725182a021a07296 box17503_12_gram1431_run16_eq (box17503_12_gram1431_run24_eq)))

def box17503_12_gram1431 : Tree 11 := .close 28 0x21a7219772969276a2859285976297a1725182a021a07296a28592859183a943954375a154a193814381a94182a053a851a8918484a1a081
private theorem box17503_12_gram1431_checked : box17503_12_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1430_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1431_run (by decide +kernel)

private def box17503_12_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1430_right.bind (run row17503Orientation.signs 8 0x8490905240a19285954354a1438182a093a853a851a850a8a285a94384a1a381a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1432_run0 : Option (Grid 11) := box17503_12_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1432_run0_eq : (box17503_12_gram1430_right.bind (run row17503Orientation.signs 8 0x8490905240a19285954354a1438182a093a853a851a850a8a285a94384a1a381a081a94182a0)) = box17503_12_gram1432_run0 := by decide +kernel

private def box17503_12_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1432_run0.bind (run row17503Orientation.signs 8 0x8490905240a19285954354a1438182a093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1432_run8 : Option (Grid 11) := box17503_12_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1432_run8_eq : (box17503_12_gram1432_run0.bind (run row17503Orientation.signs 8 0x8490905240a19285954354a1438182a093a853a851a8)) = box17503_12_gram1432_run8 := by decide +kernel

private def box17503_12_gram1432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1432_run8.bind (run row17503Orientation.signs 3 0x8490905240a1))).map Grid.toRows)
private def box17503_12_gram1432_run16 : Option (Grid 11) := box17503_12_gram1432_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1432_run16_eq : (box17503_12_gram1432_run8.bind (run row17503Orientation.signs 3 0x8490905240a1)) = box17503_12_gram1432_run16 := by decide +kernel

private theorem box17503_12_gram1432_run : box17503_12_gram1430_right.bind (run row17503Orientation.signs 19 0x8490905240a19285954354a1438182a093a853a851a850a8a285a94384a1a381a081a94182a0) = box17503_12_gram1432_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8490905240a19285954354a1438182a093a853a851a850a8a285a94384a1a381a081a94182a0 box17503_12_gram1432_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8490905240a19285954354a1438182a093a853a851a8 box17503_12_gram1432_run8_eq (box17503_12_gram1432_run16_eq))

def box17503_12_gram1432 : Tree 11 := .close 19 0x8490905240a19285954354a1438182a093a853a851a850a8a285a94384a1a381a081a94182a0
private theorem box17503_12_gram1432_checked : box17503_12_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1430_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1432_run (by decide +kernel)

def box17503_12_gram1430 : Tree 11 := .split 28 0xa285918382a093a8a285a94182a0a285918382a093a8a941a2859183938182a0918393814381a251903151a8918484a1a3819381a0818031 1 10 (119029551451253) box17503_12_gram1431 box17503_12_gram1432
private theorem box17503_12_gram1430_checked : box17503_12_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1429_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1430_run box17503_12_gram1430_left_eq box17503_12_gram1430_right_eq box17503_12_gram1431_checked box17503_12_gram1432_checked

private def box17503_12_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1429_right.bind (run row17503Orientation.signs 8 0x954354a193814381a941903153a891a851a884a1a38193818031))).map Grid.toRows)
private def box17503_12_gram1433_run0 : Option (Grid 11) := box17503_12_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1433_run0_eq : (box17503_12_gram1429_right.bind (run row17503Orientation.signs 8 0x954354a193814381a941903153a891a851a884a1a38193818031)) = box17503_12_gram1433_run0 := by decide +kernel

private def box17503_12_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1433_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a941))).map Grid.toRows)
private def box17503_12_gram1433_run8 : Option (Grid 11) := box17503_12_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1433_run8_eq : (box17503_12_gram1433_run0.bind (run row17503Orientation.signs 5 0x954354a193814381a941)) = box17503_12_gram1433_run8 := by decide +kernel

private theorem box17503_12_gram1433_run : box17503_12_gram1429_right.bind (run row17503Orientation.signs 13 0x954354a193814381a941903153a891a851a884a1a38193818031) = box17503_12_gram1433_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x954354a193814381a941903153a891a851a884a1a38193818031 box17503_12_gram1433_run0_eq (box17503_12_gram1433_run8_eq)

private def box17503_12_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1433_run8 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1433_left : Option (Grid 11) := box17503_12_gram1433_leftRows.map Grid.ofRows
private theorem box17503_12_gram1433_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1433_run8 0 0 1 10 (119029551451253) false = box17503_12_gram1433_left := by decide +kernel

private def box17503_12_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1433_run8 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1433_right : Option (Grid 11) := box17503_12_gram1433_rightRows.map Grid.ofRows
private theorem box17503_12_gram1433_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1433_run8 0 0 1 10 (119029551451253) true = box17503_12_gram1433_right := by decide +kernel

private def box17503_12_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1433_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a251215093a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1434_run0 : Option (Grid 11) := box17503_12_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1434_run0_eq : (box17503_12_gram1433_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a251215093a851a850a8918487a384a1a381a081)) = box17503_12_gram1434_run0 := by decide +kernel

private def box17503_12_gram1434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a2512150))).map Grid.toRows)
private def box17503_12_gram1434_run8 : Option (Grid 11) := box17503_12_gram1434_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1434_run8_eq : (box17503_12_gram1434_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a2512150)) = box17503_12_gram1434_run8 := by decide +kernel

private def box17503_12_gram1434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8))).map Grid.toRows)
private def box17503_12_gram1434_run16 : Option (Grid 11) := box17503_12_gram1434_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1434_run16_eq : (box17503_12_gram1434_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8)) = box17503_12_gram1434_run16 := by decide +kernel

private def box17503_12_gram1434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1))).map Grid.toRows)
private def box17503_12_gram1434_run24 : Option (Grid 11) := box17503_12_gram1434_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1434_run24_eq : (box17503_12_gram1434_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1)) = box17503_12_gram1434_run24 := by decide +kernel

private def box17503_12_gram1434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_run24.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram1434_run32 : Option (Grid 11) := box17503_12_gram1434_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1434_run32_eq : (box17503_12_gram1434_run24.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram1434_run32 := by decide +kernel

private theorem box17503_12_gram1434_run : box17503_12_gram1433_left.bind (run row17503Orientation.signs 35 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a251215093a851a850a8918487a384a1a381a081) = box17503_12_gram1434_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a251215093a851a850a8918487a384a1a381a081 box17503_12_gram1434_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a2512150 box17503_12_gram1434_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8 box17503_12_gram1434_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1 box17503_12_gram1434_run24_eq (box17503_12_gram1434_run32_eq))))

private def box17503_12_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1434_run32 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1434_left : Option (Grid 11) := box17503_12_gram1434_leftRows.map Grid.ofRows
private theorem box17503_12_gram1434_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1434_run32 0 0 8 10 (-56893837345843) false = box17503_12_gram1434_left := by decide +kernel

private def box17503_12_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1434_run32 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1434_right : Option (Grid 11) := box17503_12_gram1434_rightRows.map Grid.ofRows
private theorem box17503_12_gram1434_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1434_run32 0 0 8 10 (-56893837345843) true = box17503_12_gram1434_right := by decide +kernel

private def box17503_12_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a851a8a2859184a94387a184a1a381a081))).map Grid.toRows)
private def box17503_12_gram1435_run0 : Option (Grid 11) := box17503_12_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1435_run0_eq : (box17503_12_gram1434_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a851a8a2859184a94387a184a1a381a081)) = box17503_12_gram1435_run0 := by decide +kernel

private def box17503_12_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1435_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a8))).map Grid.toRows)
private def box17503_12_gram1435_run8 : Option (Grid 11) := box17503_12_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1435_run8_eq : (box17503_12_gram1435_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a8)) = box17503_12_gram1435_run8 := by decide +kernel

private def box17503_12_gram1435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1435_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a2989276))).map Grid.toRows)
private def box17503_12_gram1435_run16 : Option (Grid 11) := box17503_12_gram1435_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1435_run16_eq : (box17503_12_gram1435_run8.bind (run row17503Orientation.signs 6 0x321032a921a993a8a2989276)) = box17503_12_gram1435_run16 := by decide +kernel

private theorem box17503_12_gram1435_run : box17503_12_gram1434_left.bind (run row17503Orientation.signs 22 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a851a8a2859184a94387a184a1a381a081) = box17503_12_gram1435_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a851a8a2859184a94387a184a1a381a081 box17503_12_gram1435_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a8 box17503_12_gram1435_run8_eq (box17503_12_gram1435_run16_eq))

def box17503_12_gram1435 : Tree 11 := .close 22 0x321032a921a993a8a2989276a94392a14381a251725121a097a893a851a8a2859184a94387a184a1a381a081
private theorem box17503_12_gram1435_checked : box17503_12_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1434_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1435_run (by decide +kernel)

private def box17503_12_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1434_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a28592859184a94387a184a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1436_run0 : Option (Grid 11) := box17503_12_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1436_run0_eq : (box17503_12_gram1434_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a28592859184a94387a184a1a381a08182a0)) = box17503_12_gram1436_run0 := by decide +kernel

private def box17503_12_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1436_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a285))).map Grid.toRows)
private def box17503_12_gram1436_run8 : Option (Grid 11) := box17503_12_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1436_run8_eq : (box17503_12_gram1436_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a285)) = box17503_12_gram1436_run8 := by decide +kernel

private def box17503_12_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1436_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram1436_run16 : Option (Grid 11) := box17503_12_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1436_run16_eq : (box17503_12_gram1436_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976254a192a1a2517251)) = box17503_12_gram1436_run16 := by decide +kernel

private def box17503_12_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1436_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_12_gram1436_run24 : Option (Grid 11) := box17503_12_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1436_run24_eq : (box17503_12_gram1436_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_12_gram1436_run24 := by decide +kernel

private theorem box17503_12_gram1436_run : box17503_12_gram1434_right.bind (run row17503Orientation.signs 28 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a28592859184a94387a184a1a381a08182a0) = box17503_12_gram1436_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a28592859184a94387a184a1a381a08182a0 box17503_12_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a285 box17503_12_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28592859543976254a192a1a2517251 box17503_12_gram1436_run16_eq (box17503_12_gram1436_run24_eq)))

def box17503_12_gram1436 : Tree 11 := .close 28 0x21a7219772969276a28592859543976254a192a1a251725182a021a097a893a853a851a87296a28592859184a94387a184a1a381a08182a0
private theorem box17503_12_gram1436_checked : box17503_12_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1434_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1436_run (by decide +kernel)

def box17503_12_gram1434 : Tree 11 := .split 35 0xa28582a0a28582a0a25121a0a25121a095a8a94397a1a25121a093a89183a943a25121a093a8a25121a0a943954375a14381a251215093a851a850a8918487a384a1a381a081 8 10 (-56893837345843) box17503_12_gram1435 box17503_12_gram1436
private theorem box17503_12_gram1434_checked : box17503_12_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1433_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1434_run box17503_12_gram1434_left_eq box17503_12_gram1434_right_eq box17503_12_gram1435_checked box17503_12_gram1436_checked

private def box17503_12_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1433_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251215051a890a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_12_gram1437_run0 : Option (Grid 11) := box17503_12_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1437_run0_eq : (box17503_12_gram1433_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251215051a890a850a8a94384a1a381a081)) = box17503_12_gram1437_run0 := by decide +kernel

private def box17503_12_gram1437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1437_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251))).map Grid.toRows)
private def box17503_12_gram1437_run8 : Option (Grid 11) := box17503_12_gram1437_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1437_run8_eq : (box17503_12_gram1437_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251)) = box17503_12_gram1437_run8 := by decide +kernel

private def box17503_12_gram1437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1437_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8))).map Grid.toRows)
private def box17503_12_gram1437_run16 : Option (Grid 11) := box17503_12_gram1437_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1437_run16_eq : (box17503_12_gram1437_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8)) = box17503_12_gram1437_run16 := by decide +kernel

private def box17503_12_gram1437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1437_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_12_gram1437_run24 : Option (Grid 11) := box17503_12_gram1437_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1437_run24_eq : (box17503_12_gram1437_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_12_gram1437_run24 := by decide +kernel

private theorem box17503_12_gram1437_run : box17503_12_gram1433_right.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251215051a890a850a8a94384a1a381a081) = box17503_12_gram1437_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251215051a890a850a8a94384a1a381a081 box17503_12_gram1437_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251 box17503_12_gram1437_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8 box17503_12_gram1437_run16_eq (box17503_12_gram1437_run24_eq)))

private def box17503_12_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1437_run24 0 0 8 10 (-56893837345843) false).map Grid.toRows)
private def box17503_12_gram1437_left : Option (Grid 11) := box17503_12_gram1437_leftRows.map Grid.ofRows
private theorem box17503_12_gram1437_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1437_run24 0 0 8 10 (-56893837345843) false = box17503_12_gram1437_left := by decide +kernel

private def box17503_12_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1437_run24 0 0 8 10 (-56893837345843) true).map Grid.toRows)
private def box17503_12_gram1437_right : Option (Grid 11) := box17503_12_gram1437_rightRows.map Grid.ofRows
private theorem box17503_12_gram1437_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1437_run24 0 0 8 10 (-56893837345843) true = box17503_12_gram1437_right := by decide +kernel

private def box17503_12_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1437_left.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a850a89184a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1438_run0 : Option (Grid 11) := box17503_12_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run0_eq : (box17503_12_gram1437_left.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a850a89184a94387a184a140a1a381a081)) = box17503_12_gram1438_run0 := by decide +kernel

private def box17503_12_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a8))).map Grid.toRows)
private def box17503_12_gram1438_run8 : Option (Grid 11) := box17503_12_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run8_eq : (box17503_12_gram1438_run0.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a8)) = box17503_12_gram1438_run8 := by decide +kernel

private def box17503_12_gram1438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381))).map Grid.toRows)
private def box17503_12_gram1438_run16 : Option (Grid 11) := box17503_12_gram1438_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run16_eq : (box17503_12_gram1438_run8.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381)) = box17503_12_gram1438_run16 := by decide +kernel

private def box17503_12_gram1438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a8))).map Grid.toRows)
private def box17503_12_gram1438_run24 : Option (Grid 11) := box17503_12_gram1438_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run24_eq : (box17503_12_gram1438_run16.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a8)) = box17503_12_gram1438_run24 := by decide +kernel

private def box17503_12_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a2517251))).map Grid.toRows)
private def box17503_12_gram1438_run32 : Option (Grid 11) := box17503_12_gram1438_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run32_eq : (box17503_12_gram1438_run24.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a2517251)) = box17503_12_gram1438_run32 := by decide +kernel

private def box17503_12_gram1438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5))).map Grid.toRows)
private def box17503_12_gram1438_run40 : Option (Grid 11) := box17503_12_gram1438_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run40_eq : (box17503_12_gram1438_run32.bind (run row17503Orientation.signs 8 0x9052504292a1a251a94121a0918050a84298927682a5)) = box17503_12_gram1438_run40 := by decide +kernel

private def box17503_12_gram1438_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1438_run40.bind (run row17503Orientation.signs 3 0x9052504292a1))).map Grid.toRows)
private def box17503_12_gram1438_run48 : Option (Grid 11) := box17503_12_gram1438_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1438_run48_eq : (box17503_12_gram1438_run40.bind (run row17503Orientation.signs 3 0x9052504292a1)) = box17503_12_gram1438_run48 := by decide +kernel

private theorem box17503_12_gram1438_run : box17503_12_gram1437_left.bind (run row17503Orientation.signs 51 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a850a89184a94387a184a140a1a381a081) = box17503_12_gram1438_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a850a89184a94387a184a140a1a381a081 box17503_12_gram1438_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a8 box17503_12_gram1438_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381 box17503_12_gram1438_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a8 box17503_12_gram1438_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a2517251 box17503_12_gram1438_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504292a1a251a94121a0918050a84298927682a5 box17503_12_gram1438_run40_eq (box17503_12_gram1438_run48_eq))))))

def box17503_12_gram1438 : Tree 11 := .close 51 0x9052504292a1a251a94121a0918050a84298927682a5829591849043905292a14381a25172514251a04121a08490913097a895a893a84098a9439043905275a154a192a14381a251503121a095a893a853a891a851a850a89184a94387a184a140a1a381a081
private theorem box17503_12_gram1438_checked : box17503_12_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1437_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1438_run (by decide +kernel)

private def box17503_12_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1437_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a8918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1439_run0 : Option (Grid 11) := box17503_12_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1439_run0_eq : (box17503_12_gram1437_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a8918487a3a94384a140a1a381a081a25121a0)) = box17503_12_gram1439_run0 := by decide +kernel

private def box17503_12_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1439_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a89184))).map Grid.toRows)
private def box17503_12_gram1439_run8 : Option (Grid 11) := box17503_12_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1439_run8_eq : (box17503_12_gram1439_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a89184)) = box17503_12_gram1439_run8 := by decide +kernel

private def box17503_12_gram1439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1439_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a0))).map Grid.toRows)
private def box17503_12_gram1439_run16 : Option (Grid 11) := box17503_12_gram1439_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1439_run16_eq : (box17503_12_gram1439_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a0)) = box17503_12_gram1439_run16 := by decide +kernel

private def box17503_12_gram1439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1439_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a98091409130409872969276))).map Grid.toRows)
private def box17503_12_gram1439_run24 : Option (Grid 11) := box17503_12_gram1439_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1439_run24_eq : (box17503_12_gram1439_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941a04121a0a98091409130409872969276)) = box17503_12_gram1439_run24 := by decide +kernel

private def box17503_12_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1439_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941))).map Grid.toRows)
private def box17503_12_gram1439_run32 : Option (Grid 11) := box17503_12_gram1439_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1439_run32_eq : (box17503_12_gram1439_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a271a251a941)) = box17503_12_gram1439_run32 := by decide +kernel

private theorem box17503_12_gram1439_run : box17503_12_gram1437_right.bind (run row17503Orientation.signs 40 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a8918487a3a94384a140a1a381a081a25121a0) = box17503_12_gram1439_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a8918487a3a94384a140a1a381a081a25121a0 box17503_12_gram1439_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a89184 box17503_12_gram1439_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a0 box17503_12_gram1439_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x1053509292a190a150a1a271a251a941a04121a0a98091409130409872969276 box17503_12_gram1439_run24_eq (box17503_12_gram1439_run32_eq))))

def box17503_12_gram1439 : Tree 11 := .close 40 0x1053509292a190a150a1a271a251a941a04121a0a9809140913040987296927692859043905292a1a2517251503182a021a097a895a893a853a851a850a8918487a3a94384a140a1a381a081a25121a0
private theorem box17503_12_gram1439_checked : box17503_12_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1437_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1439_run (by decide +kernel)

def box17503_12_gram1437 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a25121a0a25121a093a8a943a25121a093a887a575a14381a251215051a890a850a8a94384a1a381a081 8 10 (-56893837345843) box17503_12_gram1438 box17503_12_gram1439
private theorem box17503_12_gram1437_checked : box17503_12_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1433_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1437_run box17503_12_gram1437_left_eq box17503_12_gram1437_right_eq box17503_12_gram1438_checked box17503_12_gram1439_checked

def box17503_12_gram1433 : Tree 11 := .split 13 0x954354a193814381a941903153a891a851a884a1a38193818031 1 10 (119029551451253) box17503_12_gram1434 box17503_12_gram1437
private theorem box17503_12_gram1433_checked : box17503_12_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1429_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1433_run box17503_12_gram1433_left_eq box17503_12_gram1433_right_eq box17503_12_gram1434_checked box17503_12_gram1437_checked

def box17503_12_gram1429 : Tree 11 := .split 1 0x91a8 1 8 (187740317091245) box17503_12_gram1430 box17503_12_gram1433
private theorem box17503_12_gram1429_checked : box17503_12_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1429_run box17503_12_gram1429_left_eq box17503_12_gram1429_right_eq box17503_12_gram1430_checked box17503_12_gram1433_checked

def box17503_12_gram1415 : Tree 11 := .split 1 0x51a4 8 10 (-63107408756384) box17503_12_gram1416 box17503_12_gram1429
theorem box17503_12_gram1415_checked : box17503_12_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1397_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1415_run box17503_12_gram1415_left_eq box17503_12_gram1415_right_eq box17503_12_gram1416_checked box17503_12_gram1429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
