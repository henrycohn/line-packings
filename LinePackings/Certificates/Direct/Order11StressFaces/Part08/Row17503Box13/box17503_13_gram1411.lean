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
private def box17503_13_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1395_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_13_gram1411_run0 : Option (Grid 11) := box17503_13_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1411_run0_eq : (box17503_13_gram1395_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_13_gram1411_run0 := by decide +kernel

private theorem box17503_13_gram1411_run : box17503_13_gram1395_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_13_gram1411_run0 :=
  box17503_13_gram1411_run0_eq

private def box17503_13_gram1411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1411_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1411_left : Option (Grid 11) := box17503_13_gram1411_leftRows.map Grid.ofRows
private theorem box17503_13_gram1411_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1411_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1411_left := by decide +kernel

private def box17503_13_gram1411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1411_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1411_right : Option (Grid 11) := box17503_13_gram1411_rightRows.map Grid.ofRows
private theorem box17503_13_gram1411_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1411_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1411_right := by decide +kernel

private def box17503_13_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1411_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081903151a89184a08384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1412_run0 : Option (Grid 11) := box17503_13_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1412_run0_eq : (box17503_13_gram1411_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081903151a89184a08384a1a38193818031)) = box17503_13_gram1412_run0 := by decide +kernel

private def box17503_13_gram1412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1412_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081))).map Grid.toRows)
private def box17503_13_gram1412_run8 : Option (Grid 11) := box17503_13_gram1412_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1412_run8_eq : (box17503_13_gram1412_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081)) = box17503_13_gram1412_run8 := by decide +kernel

private def box17503_13_gram1412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1412_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1412_run16 : Option (Grid 11) := box17503_13_gram1412_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1412_run16_eq : (box17503_13_gram1412_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_13_gram1412_run16 := by decide +kernel

private theorem box17503_13_gram1412_run : box17503_13_gram1411_left.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081903151a89184a08384a1a38193818031) = box17503_13_gram1412_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081903151a89184a08384a1a38193818031 box17503_13_gram1412_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081 box17503_13_gram1412_run8_eq (box17503_13_gram1412_run16_eq))

private def box17503_13_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1412_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1412_left : Option (Grid 11) := box17503_13_gram1412_leftRows.map Grid.ofRows
private theorem box17503_13_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1412_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1412_left := by decide +kernel

private def box17503_13_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1412_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1412_right : Option (Grid 11) := box17503_13_gram1412_rightRows.map Grid.ofRows
private theorem box17503_13_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1412_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1412_right := by decide +kernel

private def box17503_13_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1412_left.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a89384918475a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1413_run0 : Option (Grid 11) := box17503_13_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1413_run0_eq : (box17503_13_gram1412_left.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a89384918475a184a1a381a081a25121a0)) = box17503_13_gram1413_run0 := by decide +kernel

private def box17503_13_gram1413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1413_run0.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a8))).map Grid.toRows)
private def box17503_13_gram1413_run8 : Option (Grid 11) := box17503_13_gram1413_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1413_run8_eq : (box17503_13_gram1413_run0.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a8)) = box17503_13_gram1413_run8 := by decide +kernel

private def box17503_13_gram1413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1413_run8.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1))).map Grid.toRows)
private def box17503_13_gram1413_run16 : Option (Grid 11) := box17503_13_gram1413_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1413_run16_eq : (box17503_13_gram1413_run8.bind (run row17503Orientation.signs 8 0xa5215120a21021a921a772969276a285a94397a192a1)) = box17503_13_gram1413_run16 := by decide +kernel

private def box17503_13_gram1413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1413_run16.bind (run row17503Orientation.signs 3 0xa5215120a210))).map Grid.toRows)
private def box17503_13_gram1413_run24 : Option (Grid 11) := box17503_13_gram1413_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1413_run24_eq : (box17503_13_gram1413_run16.bind (run row17503Orientation.signs 3 0xa5215120a210)) = box17503_13_gram1413_run24 := by decide +kernel

private theorem box17503_13_gram1413_run : box17503_13_gram1412_left.bind (run row17503Orientation.signs 27 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a89384918475a184a1a381a081a25121a0) = box17503_13_gram1413_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a89384918475a184a1a381a081a25121a0 box17503_13_gram1413_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a8 box17503_13_gram1413_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa5215120a21021a921a772969276a285a94397a192a1 box17503_13_gram1413_run16_eq (box17503_13_gram1413_run24_eq)))

def box17503_13_gram1413 : Tree 11 := .close 27 0xa5215120a21021a921a772969276a285a94397a192a14381a2517251a94182a021a051a850a89384918475a184a1a381a081a25121a0
private theorem box17503_13_gram1413_checked : box17503_13_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1412_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1413_run (by decide +kernel)

private def box17503_13_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1412_right.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a850a89184908484a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram1414_run0 : Option (Grid 11) := box17503_13_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run0_eq : (box17503_13_gram1412_right.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a850a89184908484a140a1a381a081a941)) = box17503_13_gram1414_run0 := by decide +kernel

private def box17503_13_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1414_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a8))).map Grid.toRows)
private def box17503_13_gram1414_run8 : Option (Grid 11) := box17503_13_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run8_eq : (box17503_13_gram1414_run0.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a8)) = box17503_13_gram1414_run8 := by decide +kernel

private def box17503_13_gram1414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1414_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a9439543))).map Grid.toRows)
private def box17503_13_gram1414_run16 : Option (Grid 11) := box17503_13_gram1414_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run16_eq : (box17503_13_gram1414_run8.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a9439543)) = box17503_13_gram1414_run16 := by decide +kernel

private def box17503_13_gram1414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1414_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a943))).map Grid.toRows)
private def box17503_13_gram1414_run24 : Option (Grid 11) := box17503_13_gram1414_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run24_eq : (box17503_13_gram1414_run16.bind (run row17503Orientation.signs 8 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a943)) = box17503_13_gram1414_run24 := by decide +kernel

private def box17503_13_gram1414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1414_run24.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276917297629052))).map Grid.toRows)
private def box17503_13_gram1414_run32 : Option (Grid 11) := box17503_13_gram1414_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run32_eq : (box17503_13_gram1414_run24.bind (run row17503Orientation.signs 8 0x809490a2a941a041918040989276917297629052)) = box17503_13_gram1414_run32 := by decide +kernel

private def box17503_13_gram1414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1414_run32.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_13_gram1414_run40 : Option (Grid 11) := box17503_13_gram1414_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1414_run40_eq : (box17503_13_gram1414_run32.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_13_gram1414_run40 := by decide +kernel

private theorem box17503_13_gram1414_run : box17503_13_gram1412_right.bind (run row17503Orientation.signs 42 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a850a89184908484a140a1a381a081a941) = box17503_13_gram1414_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a850a89184908484a140a1a381a081a941 box17503_13_gram1414_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a8 box17503_13_gram1414_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a9439543 box17503_13_gram1414_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a943 box17503_13_gram1414_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a941a041918040989276917297629052 box17503_13_gram1414_run32_eq (box17503_13_gram1414_run40_eq)))))

def box17503_13_gram1414 : Tree 11 := .close 42 0x809490a2a941a04191804098927691729762905297a192a1a251502121a072969276a94397a192a1a251725121a093a8a943954375a154a193814381a25121a091a851a850a89184908484a140a1a381a081a941
private theorem box17503_13_gram1414_checked : box17503_13_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1412_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1414_run (by decide +kernel)

def box17503_13_gram1412 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a25121a0a25121a0a2514381a081903151a89184a08384a1a38193818031 1 10 (107402298732381) box17503_13_gram1413 box17503_13_gram1414
private theorem box17503_13_gram1412_checked : box17503_13_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1411_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1412_run box17503_13_gram1412_left_eq box17503_13_gram1412_right_eq box17503_13_gram1413_checked box17503_13_gram1414_checked

private def box17503_13_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1411_right.bind (run row17503Orientation.signs 8 0x7453954375a154a14381904153a891a851a8a08384a140a1a3818031))).map Grid.toRows)
private def box17503_13_gram1415_run0 : Option (Grid 11) := box17503_13_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1415_run0_eq : (box17503_13_gram1411_right.bind (run row17503Orientation.signs 8 0x7453954375a154a14381904153a891a851a8a08384a140a1a3818031)) = box17503_13_gram1415_run0 := by decide +kernel

private def box17503_13_gram1415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1415_run0.bind (run row17503Orientation.signs 6 0x7453954375a154a143819041))).map Grid.toRows)
private def box17503_13_gram1415_run8 : Option (Grid 11) := box17503_13_gram1415_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1415_run8_eq : (box17503_13_gram1415_run0.bind (run row17503Orientation.signs 6 0x7453954375a154a143819041)) = box17503_13_gram1415_run8 := by decide +kernel

private theorem box17503_13_gram1415_run : box17503_13_gram1411_right.bind (run row17503Orientation.signs 14 0x7453954375a154a14381904153a891a851a8a08384a140a1a3818031) = box17503_13_gram1415_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x7453954375a154a14381904153a891a851a8a08384a140a1a3818031 box17503_13_gram1415_run0_eq (box17503_13_gram1415_run8_eq)

private def box17503_13_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1415_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1415_left : Option (Grid 11) := box17503_13_gram1415_leftRows.map Grid.ofRows
private theorem box17503_13_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1415_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1415_left := by decide +kernel

private def box17503_13_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1415_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1415_right : Option (Grid 11) := box17503_13_gram1415_rightRows.map Grid.ofRows
private theorem box17503_13_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1415_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1415_right := by decide +kernel

private def box17503_13_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1415_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25121a051a874a190a1a081a251a941))).map Grid.toRows)
private def box17503_13_gram1416_run0 : Option (Grid 11) := box17503_13_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1416_run0_eq : (box17503_13_gram1415_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1a25121a051a874a190a1a081a251a941)) = box17503_13_gram1416_run0 := by decide +kernel

private def box17503_13_gram1416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1416_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1))).map Grid.toRows)
private def box17503_13_gram1416_run8 : Option (Grid 11) := box17503_13_gram1416_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1416_run8_eq : (box17503_13_gram1416_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a087a575a1)) = box17503_13_gram1416_run8 := by decide +kernel

private theorem box17503_13_gram1416_run : box17503_13_gram1415_left.bind (run row17503Orientation.signs 16 0xa25121a0a25121a0a25121a087a575a1a25121a051a874a190a1a081a251a941) = box17503_13_gram1416_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a25121a087a575a1a25121a051a874a190a1a081a251a941 box17503_13_gram1416_run0_eq (box17503_13_gram1416_run8_eq)

private def box17503_13_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1416_run8 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1416_left : Option (Grid 11) := box17503_13_gram1416_leftRows.map Grid.ofRows
private theorem box17503_13_gram1416_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1416_run8 0 0 8 10 (-82646686433209) false = box17503_13_gram1416_left := by decide +kernel

private def box17503_13_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1416_run8 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1416_right : Option (Grid 11) := box17503_13_gram1416_rightRows.map Grid.ofRows
private theorem box17503_13_gram1416_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1416_run8 0 0 8 10 (-82646686433209) true = box17503_13_gram1416_right := by decide +kernel

private def box17503_13_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1416_left.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a851a850a8918487a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1417_run0 : Option (Grid 11) := box17503_13_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run0_eq : (box17503_13_gram1416_left.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a851a850a8918487a184a140a1a381a081)) = box17503_13_gram1417_run0 := by decide +kernel

private def box17503_13_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run0.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram1417_run8 : Option (Grid 11) := box17503_13_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run8_eq : (box17503_13_gram1417_run0.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a8)) = box17503_13_gram1417_run8 := by decide +kernel

private def box17503_13_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run8.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a8))).map Grid.toRows)
private def box17503_13_gram1417_run16 : Option (Grid 11) := box17503_13_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run16_eq : (box17503_13_gram1417_run8.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a8)) = box17503_13_gram1417_run16 := by decide +kernel

private def box17503_13_gram1417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run16.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a032107296))).map Grid.toRows)
private def box17503_13_gram1417_run24 : Option (Grid 11) := box17503_13_gram1417_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run24_eq : (box17503_13_gram1417_run16.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a032107296)) = box17503_13_gram1417_run24 := by decide +kernel

private def box17503_13_gram1417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run24.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a1))).map Grid.toRows)
private def box17503_13_gram1417_run32 : Option (Grid 11) := box17503_13_gram1417_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run32_eq : (box17503_13_gram1417_run24.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a1)) = box17503_13_gram1417_run32 := by decide +kernel

private def box17503_13_gram1417_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run32.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497))).map Grid.toRows)
private def box17503_13_gram1417_run40 : Option (Grid 11) := box17503_13_gram1417_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run40_eq : (box17503_13_gram1417_run32.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497)) = box17503_13_gram1417_run40 := by decide +kernel

private def box17503_13_gram1417_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run40.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a0419041))).map Grid.toRows)
private def box17503_13_gram1417_run48 : Option (Grid 11) := box17503_13_gram1417_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run48_eq : (box17503_13_gram1417_run40.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a0419041)) = box17503_13_gram1417_run48 := by decide +kernel

private def box17503_13_gram1417_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run48.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a1))).map Grid.toRows)
private def box17503_13_gram1417_run56 : Option (Grid 11) := box17503_13_gram1417_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run56_eq : (box17503_13_gram1417_run48.bind (run row17503Orientation.signs 8 0x7064604364926392709260926372607297629052643292a1)) = box17503_13_gram1417_run56 := by decide +kernel

private def box17503_13_gram1417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1417_run56.bind (run row17503Orientation.signs 4 0x7064604364926392))).map Grid.toRows)
private def box17503_13_gram1417_run64 : Option (Grid 11) := box17503_13_gram1417_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1417_run64_eq : (box17503_13_gram1417_run56.bind (run row17503Orientation.signs 4 0x7064604364926392)) = box17503_13_gram1417_run64 := by decide +kernel

private theorem box17503_13_gram1417_run : box17503_13_gram1416_left.bind (run row17503Orientation.signs 68 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a851a850a8918487a184a140a1a381a081) = box17503_13_gram1417_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a851a850a8918487a184a140a1a381a081 box17503_13_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a8 box17503_13_gram1417_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a8 box17503_13_gram1417_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a032107296 box17503_13_gram1417_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a1 box17503_13_gram1417_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497 box17503_13_gram1417_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a0419041 box17503_13_gram1417_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x7064604364926392709260926372607297629052643292a1 box17503_13_gram1417_run56_eq (box17503_13_gram1417_run64_eq))))))))

def box17503_13_gram1417 : Tree 11 := .close 68 0x7064604364926392709260926372607297629052643292a142a170a1a271a2517251a941a041904140319180213043104210321040986497729692763294908463729762905292a142a1a25172513251502121a0321072969276a2517251425121a097a895a893a875a192a14381a251a94121a053a891a851a850a8918487a184a140a1a381a081
private theorem box17503_13_gram1417_checked : box17503_13_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1416_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1417_run (by decide +kernel)

private def box17503_13_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1416_right.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1418_run0 : Option (Grid 11) := box17503_13_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1418_run0_eq : (box17503_13_gram1416_right.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0)) = box17503_13_gram1418_run0 := by decide +kernel

private def box17503_13_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1418_run0.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a8))).map Grid.toRows)
private def box17503_13_gram1418_run8 : Option (Grid 11) := box17503_13_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1418_run8_eq : (box17503_13_gram1418_run0.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a8)) = box17503_13_gram1418_run8 := by decide +kernel

private def box17503_13_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1418_run8.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a1))).map Grid.toRows)
private def box17503_13_gram1418_run16 : Option (Grid 11) := box17503_13_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1418_run16_eq : (box17503_13_gram1418_run8.bind (run row17503Orientation.signs 8 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a1)) = box17503_13_gram1418_run16 := by decide +kernel

private def box17503_13_gram1418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1418_run16.bind (run row17503Orientation.signs 8 0x934242a1a271a25142513251213051203210))).map Grid.toRows)
private def box17503_13_gram1418_run24 : Option (Grid 11) := box17503_13_gram1418_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1418_run24_eq : (box17503_13_gram1418_run16.bind (run row17503Orientation.signs 8 0x934242a1a271a25142513251213051203210)) = box17503_13_gram1418_run24 := by decide +kernel

private def box17503_13_gram1418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1418_run24.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_13_gram1418_run32 : Option (Grid 11) := box17503_13_gram1418_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1418_run32_eq : (box17503_13_gram1418_run24.bind (run row17503Orientation.signs 1 0x9342)) = box17503_13_gram1418_run32 := by decide +kernel

private theorem box17503_13_gram1418_run : box17503_13_gram1416_right.bind (run row17503Orientation.signs 33 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0) = box17503_13_gram1418_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0 box17503_13_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a8 box17503_13_gram1418_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a1 box17503_13_gram1418_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x934242a1a271a25142513251213051203210 box17503_13_gram1418_run24_eq (box17503_13_gram1418_run32_eq))))

def box17503_13_gram1418 : Tree 11 := .close 33 0x934242a1a271a2514251325121305120321032a921a993a842987296927682a597a192a14381a2517251a94121a053a891a851a850a8918484a1a381a081a25121a0
private theorem box17503_13_gram1418_checked : box17503_13_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1416_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1418_run (by decide +kernel)

def box17503_13_gram1416 : Tree 11 := .split 16 0xa25121a0a25121a0a25121a087a575a1a25121a051a874a190a1a081a251a941 8 10 (-82646686433209) box17503_13_gram1417 box17503_13_gram1418
private theorem box17503_13_gram1416_checked : box17503_13_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1415_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1416_run box17503_13_gram1416_left_eq box17503_13_gram1416_right_eq box17503_13_gram1417_checked box17503_13_gram1418_checked

private def box17503_13_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1415_right.bind (run row17503Orientation.signs 6 0xa251215050a891a474a1a081))).map Grid.toRows)
private def box17503_13_gram1419_run0 : Option (Grid 11) := box17503_13_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1419_run0_eq : (box17503_13_gram1415_right.bind (run row17503Orientation.signs 6 0xa251215050a891a474a1a081)) = box17503_13_gram1419_run0 := by decide +kernel

private theorem box17503_13_gram1419_run : box17503_13_gram1415_right.bind (run row17503Orientation.signs 6 0xa251215050a891a474a1a081) = box17503_13_gram1419_run0 :=
  box17503_13_gram1419_run0_eq

private def box17503_13_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1419_run0 0 0 8 10 (-82646686433209) false).map Grid.toRows)
private def box17503_13_gram1419_left : Option (Grid 11) := box17503_13_gram1419_leftRows.map Grid.ofRows
private theorem box17503_13_gram1419_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1419_run0 0 0 8 10 (-82646686433209) false = box17503_13_gram1419_left := by decide +kernel

private def box17503_13_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1419_run0 0 0 8 10 (-82646686433209) true).map Grid.toRows)
private def box17503_13_gram1419_right : Option (Grid 11) := box17503_13_gram1419_rightRows.map Grid.ofRows
private theorem box17503_13_gram1419_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1419_run0 0 0 8 10 (-82646686433209) true = box17503_13_gram1419_right := by decide +kernel

private def box17503_13_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1419_left.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1420_run0 : Option (Grid 11) := box17503_13_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run0_eq : (box17503_13_gram1419_left.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0)) = box17503_13_gram1420_run0 := by decide +kernel

private def box17503_13_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run0.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a0))).map Grid.toRows)
private def box17503_13_gram1420_run8 : Option (Grid 11) := box17503_13_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run8_eq : (box17503_13_gram1420_run0.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a0)) = box17503_13_gram1420_run8 := by decide +kernel

private def box17503_13_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run8.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210325121303210325121303210619443513251))).map Grid.toRows)
private def box17503_13_gram1420_run16 : Option (Grid 11) := box17503_13_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run16_eq : (box17503_13_gram1420_run8.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210325121303210325121303210619443513251)) = box17503_13_gram1420_run16 := by decide +kernel

private def box17503_13_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run16.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032103251))).map Grid.toRows)
private def box17503_13_gram1420_run24 : Option (Grid 11) := box17503_13_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run24_eq : (box17503_13_gram1420_run16.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032103251)) = box17503_13_gram1420_run24 := by decide +kernel

private def box17503_13_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run24.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1))).map Grid.toRows)
private def box17503_13_gram1420_run32 : Option (Grid 11) := box17503_13_gram1420_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run32_eq : (box17503_13_gram1420_run24.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1)) = box17503_13_gram1420_run32 := by decide +kernel

private def box17503_13_gram1420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run32.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a1725121303210729642769762))).map Grid.toRows)
private def box17503_13_gram1420_run40 : Option (Grid 11) := box17503_13_gram1420_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run40_eq : (box17503_13_gram1420_run32.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372605292a1725121303210729642769762)) = box17503_13_gram1420_run40 := by decide +kernel

private def box17503_13_gram1420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run40.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372))).map Grid.toRows)
private def box17503_13_gram1420_run48 : Option (Grid 11) := box17503_13_gram1420_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run48_eq : (box17503_13_gram1420_run40.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a251725165212130612032103254429365926372)) = box17503_13_gram1420_run48 := by decide +kernel

private def box17503_13_gram1420_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1420_run48.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a2517251))).map Grid.toRows)
private def box17503_13_gram1420_run56 : Option (Grid 11) := box17503_13_gram1420_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1420_run56_eq : (box17503_13_gram1420_run48.bind (run row17503Orientation.signs 8 0x217661949142643242a16451a2517251)) = box17503_13_gram1420_run56 := by decide +kernel

private theorem box17503_13_gram1420_run : box17503_13_gram1419_left.bind (run row17503Orientation.signs 64 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0) = box17503_13_gram1420_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0 box17503_13_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a0 box17503_13_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a251325121303210325121303210325121303210325121303210619443513251 box17503_13_gram1420_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a2513251213032103251213032103251 box17503_13_gram1420_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1 box17503_13_gram1420_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x217661949142643242a16451a251725165212130612032103254429365926372605292a1725121303210729642769762 box17503_13_gram1420_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x217661949142643242a16451a251725165212130612032103254429365926372 box17503_13_gram1420_run48_eq (box17503_13_gram1420_run56_eq)))))))

def box17503_13_gram1420 : Tree 11 := .close 64 0x217661949142643242a16451a251725165212130612032103254429365926372605292a172512130321072964276976292a1a2517251325121303210729692a1a25132512130321032512130321032512130321032512130321061944351325121a064a993a875a154a1a251a94121a053a891a851a850a8a381a081a25121a0
private theorem box17503_13_gram1420_checked : box17503_13_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1419_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1420_run (by decide +kernel)

private def box17503_13_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1419_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a875a1a251a94191a851a884a1a381a08121a0))).map Grid.toRows)
private def box17503_13_gram1421_run0 : Option (Grid 11) := box17503_13_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1421_run0_eq : (box17503_13_gram1419_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a875a1a251a94191a851a884a1a381a08121a0)) = box17503_13_gram1421_run0 := by decide +kernel

private def box17503_13_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1421_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a875a1))).map Grid.toRows)
private def box17503_13_gram1421_run8 : Option (Grid 11) := box17503_13_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1421_run8_eq : (box17503_13_gram1421_run0.bind (run row17503Orientation.signs 6 0xa25121a0a25121a093a875a1)) = box17503_13_gram1421_run8 := by decide +kernel

private theorem box17503_13_gram1421_run : box17503_13_gram1419_right.bind (run row17503Orientation.signs 14 0xa25121a0a25121a093a875a1a251a94191a851a884a1a381a08121a0) = box17503_13_gram1421_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a093a875a1a251a94191a851a884a1a381a08121a0 box17503_13_gram1421_run0_eq (box17503_13_gram1421_run8_eq)

private def box17503_13_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1421_run8 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1421_left : Option (Grid 11) := box17503_13_gram1421_leftRows.map Grid.ofRows
private theorem box17503_13_gram1421_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1421_run8 0 0 1 8 (194224764434094) false = box17503_13_gram1421_left := by decide +kernel

private def box17503_13_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1421_run8 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1421_right : Option (Grid 11) := box17503_13_gram1421_rightRows.map Grid.ofRows
private theorem box17503_13_gram1421_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1421_run8 0 0 1 8 (194224764434094) true = box17503_13_gram1421_right := by decide +kernel

private def box17503_13_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1421_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a38143817251))).map Grid.toRows)
private def box17503_13_gram1422_run0 : Option (Grid 11) := box17503_13_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1422_run0_eq : (box17503_13_gram1421_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a943a38143817251)) = box17503_13_gram1422_run0 := by decide +kernel

private def box17503_13_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1422_run0.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_13_gram1422_run8 : Option (Grid 11) := box17503_13_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1422_run8_eq : (box17503_13_gram1422_run0.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_13_gram1422_run8 := by decide +kernel

private theorem box17503_13_gram1422_run : box17503_13_gram1421_left.bind (run row17503Orientation.signs 11 0x321032a921a993a89276918497a3a943a38143817251) = box17503_13_gram1422_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a89276918497a3a943a38143817251 box17503_13_gram1422_run0_eq (box17503_13_gram1422_run8_eq)

def box17503_13_gram1422 : Tree 11 := .close 11 0x321032a921a993a89276918497a3a943a38143817251
private theorem box17503_13_gram1422_checked : box17503_13_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1421_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1422_run (by decide +kernel)

private def box17503_13_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1421_right.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a993a891a851a89276918497a3a94384a1a3814381a251725121a0))).map Grid.toRows)
private def box17503_13_gram1423_run0 : Option (Grid 11) := box17503_13_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1423_run0_eq : (box17503_13_gram1421_right.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a993a891a851a89276918497a3a94384a1a3814381a251725121a0)) = box17503_13_gram1423_run0 := by decide +kernel

private def box17503_13_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1423_run0.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a993a891a851a892769184))).map Grid.toRows)
private def box17503_13_gram1423_run8 : Option (Grid 11) := box17503_13_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1423_run8_eq : (box17503_13_gram1423_run0.bind (run row17503Orientation.signs 8 0xa291a251a9212130321032a993a891a851a892769184)) = box17503_13_gram1423_run8 := by decide +kernel

private def box17503_13_gram1423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1423_run8.bind (run row17503Orientation.signs 3 0xa291a251a921))).map Grid.toRows)
private def box17503_13_gram1423_run16 : Option (Grid 11) := box17503_13_gram1423_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1423_run16_eq : (box17503_13_gram1423_run8.bind (run row17503Orientation.signs 3 0xa291a251a921)) = box17503_13_gram1423_run16 := by decide +kernel

private theorem box17503_13_gram1423_run : box17503_13_gram1421_right.bind (run row17503Orientation.signs 19 0xa291a251a9212130321032a993a891a851a89276918497a3a94384a1a3814381a251725121a0) = box17503_13_gram1423_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa291a251a9212130321032a993a891a851a89276918497a3a94384a1a3814381a251725121a0 box17503_13_gram1423_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a9212130321032a993a891a851a892769184 box17503_13_gram1423_run8_eq (box17503_13_gram1423_run16_eq))

def box17503_13_gram1423 : Tree 11 := .close 19 0xa291a251a9212130321032a993a891a851a89276918497a3a94384a1a3814381a251725121a0
private theorem box17503_13_gram1423_checked : box17503_13_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1421_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1423_run (by decide +kernel)

def box17503_13_gram1421 : Tree 11 := .split 14 0xa25121a0a25121a093a875a1a251a94191a851a884a1a381a08121a0 1 8 (194224764434094) box17503_13_gram1422 box17503_13_gram1423
private theorem box17503_13_gram1421_checked : box17503_13_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1419_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1421_run box17503_13_gram1421_left_eq box17503_13_gram1421_right_eq box17503_13_gram1422_checked box17503_13_gram1423_checked

def box17503_13_gram1419 : Tree 11 := .split 6 0xa251215050a891a474a1a081 8 10 (-82646686433209) box17503_13_gram1420 box17503_13_gram1421
private theorem box17503_13_gram1419_checked : box17503_13_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1419_run box17503_13_gram1419_left_eq box17503_13_gram1419_right_eq box17503_13_gram1420_checked box17503_13_gram1421_checked

def box17503_13_gram1415 : Tree 11 := .split 14 0x7453954375a154a14381904153a891a851a8a08384a140a1a3818031 1 10 (107402298732381) box17503_13_gram1416 box17503_13_gram1419
private theorem box17503_13_gram1415_checked : box17503_13_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1411_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1415_run box17503_13_gram1415_left_eq box17503_13_gram1415_right_eq box17503_13_gram1416_checked box17503_13_gram1419_checked

def box17503_13_gram1411 : Tree 11 := .split 1 0x91a8 1 8 (188213684013902) box17503_13_gram1412 box17503_13_gram1415
theorem box17503_13_gram1411_checked : box17503_13_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1395_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1411_run box17503_13_gram1411_left_eq box17503_13_gram1411_right_eq box17503_13_gram1412_checked box17503_13_gram1415_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
