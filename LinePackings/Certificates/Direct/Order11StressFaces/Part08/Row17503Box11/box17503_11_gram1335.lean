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
private def box17503_11_gram1335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1321_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_11_gram1335_run0 : Option (Grid 11) := box17503_11_gram1335_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1335_run0_eq : (box17503_11_gram1321_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_11_gram1335_run0 := by decide +kernel

private theorem box17503_11_gram1335_run : box17503_11_gram1321_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_11_gram1335_run0 :=
  box17503_11_gram1335_run0_eq

private def box17503_11_gram1335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1335_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1335_left : Option (Grid 11) := box17503_11_gram1335_leftRows.map Grid.ofRows
private theorem box17503_11_gram1335_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1335_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1335_left := by decide +kernel

private def box17503_11_gram1335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1335_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1335_right : Option (Grid 11) := box17503_11_gram1335_rightRows.map Grid.ofRows
private theorem box17503_11_gram1335_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1335_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1335_right := by decide +kernel

private def box17503_11_gram1336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1335_left.bind (run row17503Orientation.signs 7 0x7451903175a154a1938191a851a8))).map Grid.toRows)
private def box17503_11_gram1336_run0 : Option (Grid 11) := box17503_11_gram1336_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1336_run0_eq : (box17503_11_gram1335_left.bind (run row17503Orientation.signs 7 0x7451903175a154a1938191a851a8)) = box17503_11_gram1336_run0 := by decide +kernel

private theorem box17503_11_gram1336_run : box17503_11_gram1335_left.bind (run row17503Orientation.signs 7 0x7451903175a154a1938191a851a8) = box17503_11_gram1336_run0 :=
  box17503_11_gram1336_run0_eq

private def box17503_11_gram1336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1336_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1336_left : Option (Grid 11) := box17503_11_gram1336_leftRows.map Grid.ofRows
private theorem box17503_11_gram1336_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1336_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1336_left := by decide +kernel

private def box17503_11_gram1336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1336_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1336_right : Option (Grid 11) := box17503_11_gram1336_rightRows.map Grid.ofRows
private theorem box17503_11_gram1336_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1336_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1336_right := by decide +kernel

private def box17503_11_gram1337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1336_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25151a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1337_run0 : Option (Grid 11) := box17503_11_gram1337_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1337_run0_eq : (box17503_11_gram1336_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25151a8918487a384a1a381a0818031)) = box17503_11_gram1337_run0 := by decide +kernel

private def box17503_11_gram1337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1337_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381))).map Grid.toRows)
private def box17503_11_gram1337_run8 : Option (Grid 11) := box17503_11_gram1337_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1337_run8_eq : (box17503_11_gram1337_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381)) = box17503_11_gram1337_run8 := by decide +kernel

private def box17503_11_gram1337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1337_run8.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_11_gram1337_run16 : Option (Grid 11) := box17503_11_gram1337_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1337_run16_eq : (box17503_11_gram1337_run8.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_11_gram1337_run16 := by decide +kernel

private theorem box17503_11_gram1337_run : box17503_11_gram1336_left.bind (run row17503Orientation.signs 18 0xa28582a0a28582a0a28582a0a28582a093814381a25151a8918487a384a1a381a0818031) = box17503_11_gram1337_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa28582a0a28582a0a28582a0a28582a093814381a25151a8918487a384a1a381a0818031 box17503_11_gram1337_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a093814381 box17503_11_gram1337_run8_eq (box17503_11_gram1337_run16_eq))

private def box17503_11_gram1337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1337_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1337_left : Option (Grid 11) := box17503_11_gram1337_leftRows.map Grid.ofRows
private theorem box17503_11_gram1337_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1337_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1337_left := by decide +kernel

private def box17503_11_gram1337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1337_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1337_right : Option (Grid 11) := box17503_11_gram1337_rightRows.map Grid.ofRows
private theorem box17503_11_gram1337_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1337_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1337_right := by decide +kernel

private def box17503_11_gram1338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1337_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a94387a175a184a174a154a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1338_run0 : Option (Grid 11) := box17503_11_gram1338_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1338_run0_eq : (box17503_11_gram1337_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a94387a175a184a174a154a1a381a081a941)) = box17503_11_gram1338_run0 := by decide +kernel

private def box17503_11_gram1338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1338_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a943))).map Grid.toRows)
private def box17503_11_gram1338_run8 : Option (Grid 11) := box17503_11_gram1338_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1338_run8_eq : (box17503_11_gram1338_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a943)) = box17503_11_gram1338_run8 := by decide +kernel

private def box17503_11_gram1338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1338_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251))).map Grid.toRows)
private def box17503_11_gram1338_run16 : Option (Grid 11) := box17503_11_gram1338_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1338_run16_eq : (box17503_11_gram1338_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2859285954397a17251)) = box17503_11_gram1338_run16 := by decide +kernel

private def box17503_11_gram1338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1338_run16.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_11_gram1338_run24 : Option (Grid 11) := box17503_11_gram1338_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1338_run24_eq : (box17503_11_gram1338_run16.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_11_gram1338_run24 := by decide +kernel

private theorem box17503_11_gram1338_run : box17503_11_gram1337_left.bind (run row17503Orientation.signs 26 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a94387a175a184a174a154a1a381a081a941) = box17503_11_gram1338_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a94387a175a184a174a154a1a381a081a941 box17503_11_gram1338_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a943 box17503_11_gram1338_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a772969276a2859285954397a17251 box17503_11_gram1338_run16_eq (box17503_11_gram1338_run24_eq)))

def box17503_11_gram1338 : Tree 11 := .close 26 0x429882a742a772969276a2859285954397a17251425182a021a093a853a851a89184a94387a175a184a174a154a1a381a081a941
private theorem box17503_11_gram1338_checked : box17503_11_gram1338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1337_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1338_run (by decide +kernel)

private def box17503_11_gram1339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1337_right.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a89184a94375a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1339_run0 : Option (Grid 11) := box17503_11_gram1339_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run0_eq : (box17503_11_gram1337_right.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a89184a94375a184a140a1a381a081a941)) = box17503_11_gram1339_run0 := by decide +kernel

private def box17503_11_gram1339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1339_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a8))).map Grid.toRows)
private def box17503_11_gram1339_run8 : Option (Grid 11) := box17503_11_gram1339_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run8_eq : (box17503_11_gram1339_run0.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a8)) = box17503_11_gram1339_run8 := by decide +kernel

private def box17503_11_gram1339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1339_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a143817251))).map Grid.toRows)
private def box17503_11_gram1339_run16 : Option (Grid 11) := box17503_11_gram1339_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run16_eq : (box17503_11_gram1339_run8.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a143817251)) = box17503_11_gram1339_run16 := by decide +kernel

private def box17503_11_gram1339_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1339_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285))).map Grid.toRows)
private def box17503_11_gram1339_run24 : Option (Grid 11) := box17503_11_gram1339_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run24_eq : (box17503_11_gram1339_run16.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285)) = box17503_11_gram1339_run24 := by decide +kernel

private def box17503_11_gram1339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1339_run24.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943))).map Grid.toRows)
private def box17503_11_gram1339_run32 : Option (Grid 11) := box17503_11_gram1339_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run32_eq : (box17503_11_gram1339_run24.bind (run row17503Orientation.signs 8 0x9084409390a2905240a14381a271a041849093a8409872969276a943)) = box17503_11_gram1339_run32 := by decide +kernel

private def box17503_11_gram1339_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1339_run32.bind (run row17503Orientation.signs 6 0x9084409390a2905240a14381))).map Grid.toRows)
private def box17503_11_gram1339_run40 : Option (Grid 11) := box17503_11_gram1339_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1339_run40_eq : (box17503_11_gram1339_run32.bind (run row17503Orientation.signs 6 0x9084409390a2905240a14381)) = box17503_11_gram1339_run40 := by decide +kernel

private theorem box17503_11_gram1339_run : box17503_11_gram1337_right.bind (run row17503Orientation.signs 46 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a89184a94375a184a140a1a381a081a941) = box17503_11_gram1339_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a89184a94375a184a140a1a381a081a941 box17503_11_gram1339_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a8 box17503_11_gram1339_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a143817251 box17503_11_gram1339_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285 box17503_11_gram1339_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9084409390a2905240a14381a271a041849093a8409872969276a943 box17503_11_gram1339_run32_eq (box17503_11_gram1339_run40_eq)))))

def box17503_11_gram1339 : Tree 11 := .close 46 0x9084409390a2905240a14381a271a041849093a8409872969276a943905297a192a1725121a093a89276a285a9439543504397a175a154a14381725182a021a093a853a891a851a890a850a89184a94375a184a140a1a381a081a941
private theorem box17503_11_gram1339_checked : box17503_11_gram1339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1337_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1339_run (by decide +kernel)

def box17503_11_gram1337 : Tree 11 := .split 18 0xa28582a0a28582a0a28582a0a28582a093814381a25151a8918487a384a1a381a0818031 1 10 (118280064807941) box17503_11_gram1338 box17503_11_gram1339
private theorem box17503_11_gram1337_checked : box17503_11_gram1337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1336_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1337_run box17503_11_gram1337_left_eq box17503_11_gram1337_right_eq box17503_11_gram1338_checked box17503_11_gram1339_checked

private def box17503_11_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1336_right.bind (run row17503Orientation.signs 8 0x95439381438153a891a884a1a3818031))).map Grid.toRows)
private def box17503_11_gram1340_run0 : Option (Grid 11) := box17503_11_gram1340_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1340_run0_eq : (box17503_11_gram1336_right.bind (run row17503Orientation.signs 8 0x95439381438153a891a884a1a3818031)) = box17503_11_gram1340_run0 := by decide +kernel

private theorem box17503_11_gram1340_run : box17503_11_gram1336_right.bind (run row17503Orientation.signs 8 0x95439381438153a891a884a1a3818031) = box17503_11_gram1340_run0 :=
  box17503_11_gram1340_run0_eq

private def box17503_11_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1340_run0 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1340_left : Option (Grid 11) := box17503_11_gram1340_leftRows.map Grid.ofRows
private theorem box17503_11_gram1340_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1340_run0 0 0 1 10 (118280064807941) false = box17503_11_gram1340_left := by decide +kernel

private def box17503_11_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1340_run0 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1340_right : Option (Grid 11) := box17503_11_gram1340_rightRows.map Grid.ofRows
private theorem box17503_11_gram1340_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1340_run0 0 0 1 10 (118280064807941) true = box17503_11_gram1340_right := by decide +kernel

private def box17503_11_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1340_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a5a94375a14381a25193a851a884a190a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1341_run0 : Option (Grid 11) := box17503_11_gram1341_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1341_run0_eq : (box17503_11_gram1340_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a5a94375a14381a25193a851a884a190a1a381a081a941)) = box17503_11_gram1341_run0 := by decide +kernel

private def box17503_11_gram1341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1341_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a5a94375a14381))).map Grid.toRows)
private def box17503_11_gram1341_run8 : Option (Grid 11) := box17503_11_gram1341_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1341_run8_eq : (box17503_11_gram1341_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a887a5a94375a14381)) = box17503_11_gram1341_run8 := by decide +kernel

private def box17503_11_gram1341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1341_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram1341_run16 : Option (Grid 11) := box17503_11_gram1341_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1341_run16_eq : (box17503_11_gram1341_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram1341_run16 := by decide +kernel

private theorem box17503_11_gram1341_run : box17503_11_gram1340_left.bind (run row17503Orientation.signs 17 0xa25121a0a25121a093a887a5a94375a14381a25193a851a884a190a1a381a081a941) = box17503_11_gram1341_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a093a887a5a94375a14381a25193a851a884a190a1a381a081a941 box17503_11_gram1341_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a093a887a5a94375a14381 box17503_11_gram1341_run8_eq (box17503_11_gram1341_run16_eq))

private def box17503_11_gram1341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1341_run16 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1341_left : Option (Grid 11) := box17503_11_gram1341_leftRows.map Grid.ofRows
private theorem box17503_11_gram1341_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1341_run16 0 0 8 10 (-68374803322186) false = box17503_11_gram1341_left := by decide +kernel

private def box17503_11_gram1341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1341_run16 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1341_right : Option (Grid 11) := box17503_11_gram1341_rightRows.map Grid.ofRows
private theorem box17503_11_gram1341_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1341_run16 0 0 8 10 (-68374803322186) true = box17503_11_gram1341_right := by decide +kernel

private def box17503_11_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1341_left.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184a94387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1342_run0 : Option (Grid 11) := box17503_11_gram1342_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1342_run0_eq : (box17503_11_gram1341_left.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184a94387a184a140a1a381a081a25121a0)) = box17503_11_gram1342_run0 := by decide +kernel

private def box17503_11_gram1342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1342_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1342_run8 : Option (Grid 11) := box17503_11_gram1342_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1342_run8_eq : (box17503_11_gram1342_run0.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184)) = box17503_11_gram1342_run8 := by decide +kernel

private def box17503_11_gram1342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1342_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a25172515021))).map Grid.toRows)
private def box17503_11_gram1342_run16 : Option (Grid 11) := box17503_11_gram1342_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1342_run16_eq : (box17503_11_gram1342_run8.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a25172515021)) = box17503_11_gram1342_run16 := by decide +kernel

private def box17503_11_gram1342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1342_run16.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a9439543))).map Grid.toRows)
private def box17503_11_gram1342_run24 : Option (Grid 11) := box17503_11_gram1342_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1342_run24_eq : (box17503_11_gram1342_run16.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a9439543)) = box17503_11_gram1342_run24 := by decide +kernel

private def box17503_11_gram1342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1342_run24.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a9))).map Grid.toRows)
private def box17503_11_gram1342_run32 : Option (Grid 11) := box17503_11_gram1342_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1342_run32_eq : (box17503_11_gram1342_run24.bind (run row17503Orientation.signs 8 0x934242a1a251425132902130321032a9)) = box17503_11_gram1342_run32 := by decide +kernel

private theorem box17503_11_gram1342_run : box17503_11_gram1341_left.bind (run row17503Orientation.signs 40 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184a94387a184a140a1a381a081a25121a0) = box17503_11_gram1342_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184a94387a184a140a1a381a081a25121a0 box17503_11_gram1342_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184 box17503_11_gram1342_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a25172515021 box17503_11_gram1342_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x934242a1a251425132902130321032a921a993a84298927682a58295a9439543 box17503_11_gram1342_run24_eq (box17503_11_gram1342_run32_eq))))

def box17503_11_gram1342 : Tree 11 := .close 40 0x934242a1a251425132902130321032a921a993a84298927682a58295a94395439043905254a192a14381a2517251502121a097a895a893a853a851a850a89184a94387a184a140a1a381a081a25121a0
private theorem box17503_11_gram1342_checked : box17503_11_gram1342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1341_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1342_run (by decide +kernel)

private def box17503_11_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1341_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a851a89184a94387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram1343_run0 : Option (Grid 11) := box17503_11_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1343_run0_eq : (box17503_11_gram1341_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a097a851a89184a94387a184a1a381a081)) = box17503_11_gram1343_run0 := by decide +kernel

private def box17503_11_gram1343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1343_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a0))).map Grid.toRows)
private def box17503_11_gram1343_run8 : Option (Grid 11) := box17503_11_gram1343_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1343_run8_eq : (box17503_11_gram1343_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a9434381a251725121a0)) = box17503_11_gram1343_run8 := by decide +kernel

private def box17503_11_gram1343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1343_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_11_gram1343_run16 : Option (Grid 11) := box17503_11_gram1343_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1343_run16_eq : (box17503_11_gram1343_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_11_gram1343_run16 := by decide +kernel

private theorem box17503_11_gram1343_run : box17503_11_gram1341_right.bind (run row17503Orientation.signs 18 0x321032a921a993a89276a9434381a251725121a097a851a89184a94387a184a1a381a081) = box17503_11_gram1343_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a89276a9434381a251725121a097a851a89184a94387a184a1a381a081 box17503_11_gram1343_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276a9434381a251725121a0 box17503_11_gram1343_run8_eq (box17503_11_gram1343_run16_eq))

def box17503_11_gram1343 : Tree 11 := .close 18 0x321032a921a993a89276a9434381a251725121a097a851a89184a94387a184a1a381a081
private theorem box17503_11_gram1343_checked : box17503_11_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1341_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1343_run (by decide +kernel)

def box17503_11_gram1341 : Tree 11 := .split 17 0xa25121a0a25121a093a887a5a94375a14381a25193a851a884a190a1a381a081a941 8 10 (-68374803322186) box17503_11_gram1342 box17503_11_gram1343
private theorem box17503_11_gram1341_checked : box17503_11_gram1341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1340_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1341_run box17503_11_gram1341_left_eq box17503_11_gram1341_right_eq box17503_11_gram1342_checked box17503_11_gram1343_checked

private def box17503_11_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1340_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a0a25151a890a891a4a381a081a941))).map Grid.toRows)
private def box17503_11_gram1344_run0 : Option (Grid 11) := box17503_11_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1344_run0_eq : (box17503_11_gram1340_right.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0a25121a0a25151a890a891a4a381a081a941)) = box17503_11_gram1344_run0 := by decide +kernel

private def box17503_11_gram1344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1344_run0.bind (run row17503Orientation.signs 5 0x93a8a943a25121a0a251))).map Grid.toRows)
private def box17503_11_gram1344_run8 : Option (Grid 11) := box17503_11_gram1344_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1344_run8_eq : (box17503_11_gram1344_run0.bind (run row17503Orientation.signs 5 0x93a8a943a25121a0a251)) = box17503_11_gram1344_run8 := by decide +kernel

private theorem box17503_11_gram1344_run : box17503_11_gram1340_right.bind (run row17503Orientation.signs 13 0x93a8a943a25121a0a25121a0a25151a890a891a4a381a081a941) = box17503_11_gram1344_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a943a25121a0a25121a0a25151a890a891a4a381a081a941 box17503_11_gram1344_run0_eq (box17503_11_gram1344_run8_eq)

private def box17503_11_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1344_run8 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1344_left : Option (Grid 11) := box17503_11_gram1344_leftRows.map Grid.ofRows
private theorem box17503_11_gram1344_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1344_run8 0 0 8 10 (-68374803322186) false = box17503_11_gram1344_left := by decide +kernel

private def box17503_11_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1344_run8 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1344_right : Option (Grid 11) := box17503_11_gram1344_rightRows.map Grid.ofRows
private theorem box17503_11_gram1344_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1344_run8 0 0 8 10 (-68374803322186) true = box17503_11_gram1344_right := by decide +kernel

private def box17503_11_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1344_left.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a093a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1345_run0 : Option (Grid 11) := box17503_11_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run0_eq : (box17503_11_gram1344_left.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a093a853a851a850a884a140a1a381a081)) = box17503_11_gram1345_run0 := by decide +kernel

private def box17503_11_gram1345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a0))).map Grid.toRows)
private def box17503_11_gram1345_run8 : Option (Grid 11) := box17503_11_gram1345_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run8_eq : (box17503_11_gram1345_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a0)) = box17503_11_gram1345_run8 := by decide +kernel

private def box17503_11_gram1345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351))).map Grid.toRows)
private def box17503_11_gram1345_run16 : Option (Grid 11) := box17503_11_gram1345_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run16_eq : (box17503_11_gram1345_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351)) = box17503_11_gram1345_run16 := by decide +kernel

private def box17503_11_gram1345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a251502121303210))).map Grid.toRows)
private def box17503_11_gram1345_run24 : Option (Grid 11) := box17503_11_gram1345_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run24_eq : (box17503_11_gram1345_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a251502121303210)) = box17503_11_gram1345_run24 := by decide +kernel

private def box17503_11_gram1345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285))).map Grid.toRows)
private def box17503_11_gram1345_run32 : Option (Grid 11) := box17503_11_gram1345_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run32_eq : (box17503_11_gram1345_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285)) = box17503_11_gram1345_run32 := by decide +kernel

private def box17503_11_gram1345_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a941849091809130))).map Grid.toRows)
private def box17503_11_gram1345_run40 : Option (Grid 11) := box17503_11_gram1345_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run40_eq : (box17503_11_gram1345_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a48294429392a142a1a2514251a941849091809130)) = box17503_11_gram1345_run40 := by decide +kernel

private def box17503_11_gram1345_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1345_run40.bind (run row17503Orientation.signs 6 0x321032a882a521a482944293))).map Grid.toRows)
private def box17503_11_gram1345_run48 : Option (Grid 11) := box17503_11_gram1345_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1345_run48_eq : (box17503_11_gram1345_run40.bind (run row17503Orientation.signs 6 0x321032a882a521a482944293)) = box17503_11_gram1345_run48 := by decide +kernel

private theorem box17503_11_gram1345_run : box17503_11_gram1344_left.bind (run row17503Orientation.signs 54 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a093a853a851a850a884a140a1a381a081) = box17503_11_gram1345_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a093a853a851a850a884a140a1a381a081 box17503_11_gram1345_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a0 box17503_11_gram1345_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351 box17503_11_gram1345_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a251502121303210 box17503_11_gram1345_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285 box17503_11_gram1345_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a882a521a48294429392a142a1a2514251a941849091809130 box17503_11_gram1345_run40_eq (box17503_11_gram1345_run48_eq))))))

def box17503_11_gram1345 : Tree 11 := .close 54 0x321032a882a521a48294429392a142a1a2514251a94184909180913021304210321093a832a8409882a5a285a9439043905292a1a25150212130321093a832a882a5829595a8a94392a14351a25121a093a8a94354a14381a25121a093a853a851a850a884a140a1a381a081
private theorem box17503_11_gram1345_checked : box17503_11_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1344_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1345_run (by decide +kernel)

private def box17503_11_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1344_right.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a887a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1346_run0 : Option (Grid 11) := box17503_11_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run0_eq : (box17503_11_gram1344_right.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a887a3a94384a140a1a381a081a25121a0)) = box17503_11_gram1346_run0 := by decide +kernel

private def box17503_11_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run0.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1346_run8 : Option (Grid 11) := box17503_11_gram1346_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run8_eq : (box17503_11_gram1346_run0.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a8)) = box17503_11_gram1346_run8 := by decide +kernel

private def box17503_11_gram1346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run8.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a1))).map Grid.toRows)
private def box17503_11_gram1346_run16 : Option (Grid 11) := box17503_11_gram1346_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run16_eq : (box17503_11_gram1346_run8.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a1)) = box17503_11_gram1346_run16 := by decide +kernel

private def box17503_11_gram1346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run16.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a25172515021))).map Grid.toRows)
private def box17503_11_gram1346_run24 : Option (Grid 11) := box17503_11_gram1346_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run24_eq : (box17503_11_gram1346_run16.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a25172515021)) = box17503_11_gram1346_run24 := by decide +kernel

private def box17503_11_gram1346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run24.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a5))).map Grid.toRows)
private def box17503_11_gram1346_run32 : Option (Grid 11) := box17503_11_gram1346_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run32_eq : (box17503_11_gram1346_run24.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a5)) = box17503_11_gram1346_run32 := by decide +kernel

private def box17503_11_gram1346_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run32.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130))).map Grid.toRows)
private def box17503_11_gram1346_run40 : Option (Grid 11) := box17503_11_gram1346_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run40_eq : (box17503_11_gram1346_run32.bind (run row17503Orientation.signs 8 0x42934253439292a14381a2514251849032909180324091302130)) = box17503_11_gram1346_run40 := by decide +kernel

private def box17503_11_gram1346_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1346_run40.bind (run row17503Orientation.signs 5 0x42934253439292a14381))).map Grid.toRows)
private def box17503_11_gram1346_run48 : Option (Grid 11) := box17503_11_gram1346_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1346_run48_eq : (box17503_11_gram1346_run40.bind (run row17503Orientation.signs 5 0x42934253439292a14381)) = box17503_11_gram1346_run48 := by decide +kernel

private theorem box17503_11_gram1346_run : box17503_11_gram1344_right.bind (run row17503Orientation.signs 53 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a887a3a94384a140a1a381a081a25121a0) = box17503_11_gram1346_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a887a3a94384a140a1a381a081a25121a0 box17503_11_gram1346_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a8 box17503_11_gram1346_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a1 box17503_11_gram1346_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a25172515021 box17503_11_gram1346_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a5 box17503_11_gram1346_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x42934253439292a14381a2514251849032909180324091302130 box17503_11_gram1346_run40_eq (box17503_11_gram1346_run48_eq))))))

def box17503_11_gram1346 : Tree 11 := .close 53 0x42934253439292a14381a2514251849032909180324091302130321032a993a892a842984098927682a58295a9439043905292a1a2517251502121a097a895a893a8a94387a175a154a14381a25121a093a853a891a851a850a887a3a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1346_checked : box17503_11_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1344_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1346_run (by decide +kernel)

def box17503_11_gram1344 : Tree 11 := .split 13 0x93a8a943a25121a0a25121a0a25151a890a891a4a381a081a941 8 10 (-68374803322186) box17503_11_gram1345 box17503_11_gram1346
private theorem box17503_11_gram1344_checked : box17503_11_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1340_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1344_run box17503_11_gram1344_left_eq box17503_11_gram1344_right_eq box17503_11_gram1345_checked box17503_11_gram1346_checked

def box17503_11_gram1340 : Tree 11 := .split 8 0x95439381438153a891a884a1a3818031 1 10 (118280064807941) box17503_11_gram1341 box17503_11_gram1344
private theorem box17503_11_gram1340_checked : box17503_11_gram1340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1336_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1340_run box17503_11_gram1340_left_eq box17503_11_gram1340_right_eq box17503_11_gram1341_checked box17503_11_gram1344_checked

def box17503_11_gram1336 : Tree 11 := .split 7 0x7451903175a154a1938191a851a8 1 8 (187267179800668) box17503_11_gram1337 box17503_11_gram1340
private theorem box17503_11_gram1336_checked : box17503_11_gram1336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1335_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1336_run box17503_11_gram1336_left_eq box17503_11_gram1336_right_eq box17503_11_gram1337_checked box17503_11_gram1340_checked

private def box17503_11_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1335_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram1347_run0 : Option (Grid 11) := box17503_11_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1347_run0_eq : (box17503_11_gram1335_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram1347_run0 := by decide +kernel

private theorem box17503_11_gram1347_run : box17503_11_gram1335_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram1347_run0 :=
  box17503_11_gram1347_run0_eq

private def box17503_11_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1347_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1347_left : Option (Grid 11) := box17503_11_gram1347_leftRows.map Grid.ofRows
private theorem box17503_11_gram1347_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1347_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1347_left := by decide +kernel

private def box17503_11_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1347_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1347_right : Option (Grid 11) := box17503_11_gram1347_rightRows.map Grid.ofRows
private theorem box17503_11_gram1347_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1347_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1347_right := by decide +kernel

private def box17503_11_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1347_left.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a850a8918487a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1348_run0 : Option (Grid 11) := box17503_11_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1348_run0_eq : (box17503_11_gram1347_left.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a850a8918487a384a1a3819381a0818031)) = box17503_11_gram1348_run0 := by decide +kernel

private def box17503_11_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_run0.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a8))).map Grid.toRows)
private def box17503_11_gram1348_run8 : Option (Grid 11) := box17503_11_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1348_run8_eq : (box17503_11_gram1348_run0.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a8)) = box17503_11_gram1348_run8 := by decide +kernel

private def box17503_11_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_run8.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183))).map Grid.toRows)
private def box17503_11_gram1348_run16 : Option (Grid 11) := box17503_11_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1348_run16_eq : (box17503_11_gram1348_run8.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183)) = box17503_11_gram1348_run16 := by decide +kernel

private def box17503_11_gram1348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_run16.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_11_gram1348_run24 : Option (Grid 11) := box17503_11_gram1348_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1348_run24_eq : (box17503_11_gram1348_run16.bind (run row17503Orientation.signs 8 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0)) = box17503_11_gram1348_run24 := by decide +kernel

private def box17503_11_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_run24.bind (run row17503Orientation.signs 6 0x9285954382a093a8a285a941))).map Grid.toRows)
private def box17503_11_gram1348_run32 : Option (Grid 11) := box17503_11_gram1348_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1348_run32_eq : (box17503_11_gram1348_run24.bind (run row17503Orientation.signs 6 0x9285954382a093a8a285a941)) = box17503_11_gram1348_run32 := by decide +kernel

private theorem box17503_11_gram1348_run : box17503_11_gram1347_left.bind (run row17503Orientation.signs 38 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a850a8918487a384a1a3819381a0818031) = box17503_11_gram1348_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a850a8918487a384a1a3819381a0818031 box17503_11_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a8 box17503_11_gram1348_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a09183 box17503_11_gram1348_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0 box17503_11_gram1348_run24_eq (box17503_11_gram1348_run32_eq))))

private def box17503_11_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1348_run32 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1348_left : Option (Grid 11) := box17503_11_gram1348_leftRows.map Grid.ofRows
private theorem box17503_11_gram1348_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1348_run32 0 0 1 10 (118280064807941) false = box17503_11_gram1348_left := by decide +kernel

private def box17503_11_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1348_run32 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1348_right : Option (Grid 11) := box17503_11_gram1348_rightRows.map Grid.ofRows
private theorem box17503_11_gram1348_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1348_run32 0 0 1 10 (118280064807941) true = box17503_11_gram1348_right := by decide +kernel

private def box17503_11_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_left.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a0a980a9409184905275a184a154a140a1a081))).map Grid.toRows)
private def box17503_11_gram1349_run0 : Option (Grid 11) := box17503_11_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1349_run0_eq : (box17503_11_gram1348_left.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a0a980a9409184905275a184a154a140a1a081)) = box17503_11_gram1349_run0 := by decide +kernel

private def box17503_11_gram1349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1349_run0.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a0a980))).map Grid.toRows)
private def box17503_11_gram1349_run8 : Option (Grid 11) := box17503_11_gram1349_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1349_run8_eq : (box17503_11_gram1349_run0.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a0a980)) = box17503_11_gram1349_run8 := by decide +kernel

private theorem box17503_11_gram1349_run : box17503_11_gram1348_left.bind (run row17503Orientation.signs 16 0x92769285954397a1725182a021a0a980a9409184905275a184a154a140a1a081) = box17503_11_gram1349_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x92769285954397a1725182a021a0a980a9409184905275a184a154a140a1a081 box17503_11_gram1349_run0_eq (box17503_11_gram1349_run8_eq)

def box17503_11_gram1349 : Tree 11 := .close 16 0x92769285954397a1725182a021a0a980a9409184905275a184a154a140a1a081
private theorem box17503_11_gram1349_checked : box17503_11_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1348_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1349_run (by decide +kernel)

private def box17503_11_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1348_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a285918490849183a943905275a184a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1350_run0 : Option (Grid 11) := box17503_11_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1350_run0_eq : (box17503_11_gram1348_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a285918490849183a943905275a184a140a1a381a081)) = box17503_11_gram1350_run0 := by decide +kernel

private def box17503_11_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1350_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a28591849084))).map Grid.toRows)
private def box17503_11_gram1350_run8 : Option (Grid 11) := box17503_11_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1350_run8_eq : (box17503_11_gram1350_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a28591849084)) = box17503_11_gram1350_run8 := by decide +kernel

private def box17503_11_gram1350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1350_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a940))).map Grid.toRows)
private def box17503_11_gram1350_run16 : Option (Grid 11) := box17503_11_gram1350_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1350_run16_eq : (box17503_11_gram1350_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a940)) = box17503_11_gram1350_run16 := by decide +kernel

private def box17503_11_gram1350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1350_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a94395439762))).map Grid.toRows)
private def box17503_11_gram1350_run24 : Option (Grid 11) := box17503_11_gram1350_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1350_run24_eq : (box17503_11_gram1350_run16.bind (run row17503Orientation.signs 8 0x21a9a29882a721a772969276a2859285a94395439762)) = box17503_11_gram1350_run24 := by decide +kernel

private def box17503_11_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1350_run24.bind (run row17503Orientation.signs 3 0x21a9a29882a7))).map Grid.toRows)
private def box17503_11_gram1350_run32 : Option (Grid 11) := box17503_11_gram1350_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1350_run32_eq : (box17503_11_gram1350_run24.bind (run row17503Orientation.signs 3 0x21a9a29882a7)) = box17503_11_gram1350_run32 := by decide +kernel

private theorem box17503_11_gram1350_run : box17503_11_gram1348_right.bind (run row17503Orientation.signs 35 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a285918490849183a943905275a184a140a1a381a081) = box17503_11_gram1350_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a285918490849183a943905275a184a140a1a381a081 box17503_11_gram1350_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a28591849084 box17503_11_gram1350_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a940 box17503_11_gram1350_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a9a29882a721a772969276a2859285a94395439762 box17503_11_gram1350_run24_eq (box17503_11_gram1350_run32_eq))))

def box17503_11_gram1350 : Tree 11 := .close 35 0x21a9a29882a721a772969276a2859285a9439543976297a154a192a14381725182a021a0a94093a853a851a840987296a285918490849183a943905275a184a140a1a381a081
private theorem box17503_11_gram1350_checked : box17503_11_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1348_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1350_run (by decide +kernel)

def box17503_11_gram1348 : Tree 11 := .split 38 0x9285954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918387a154a193814381a251903153a851a850a8918487a384a1a3819381a0818031 1 10 (118280064807941) box17503_11_gram1349 box17503_11_gram1350
private theorem box17503_11_gram1348_checked : box17503_11_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1347_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1348_run box17503_11_gram1348_left_eq box17503_11_gram1348_right_eq box17503_11_gram1349_checked box17503_11_gram1350_checked

private def box17503_11_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1347_right.bind (run row17503Orientation.signs 8 0x954393a854a193814381a9419031215053a891a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1351_run0 : Option (Grid 11) := box17503_11_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1351_run0_eq : (box17503_11_gram1347_right.bind (run row17503Orientation.signs 8 0x954393a854a193814381a9419031215053a891a851a850a884a1a3819381a0818031)) = box17503_11_gram1351_run0 := by decide +kernel

private def box17503_11_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1351_run0.bind (run row17503Orientation.signs 8 0x954393a854a193814381a9419031215053a8))).map Grid.toRows)
private def box17503_11_gram1351_run8 : Option (Grid 11) := box17503_11_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1351_run8_eq : (box17503_11_gram1351_run0.bind (run row17503Orientation.signs 8 0x954393a854a193814381a9419031215053a8)) = box17503_11_gram1351_run8 := by decide +kernel

private def box17503_11_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1351_run8.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_11_gram1351_run16 : Option (Grid 11) := box17503_11_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1351_run16_eq : (box17503_11_gram1351_run8.bind (run row17503Orientation.signs 1 0x9543)) = box17503_11_gram1351_run16 := by decide +kernel

private theorem box17503_11_gram1351_run : box17503_11_gram1347_right.bind (run row17503Orientation.signs 17 0x954393a854a193814381a9419031215053a891a851a850a884a1a3819381a0818031) = box17503_11_gram1351_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x954393a854a193814381a9419031215053a891a851a850a884a1a3819381a0818031 box17503_11_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x954393a854a193814381a9419031215053a8 box17503_11_gram1351_run8_eq (box17503_11_gram1351_run16_eq))

private def box17503_11_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1351_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1351_left : Option (Grid 11) := box17503_11_gram1351_leftRows.map Grid.ofRows
private theorem box17503_11_gram1351_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1351_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1351_left := by decide +kernel

private def box17503_11_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1351_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1351_right : Option (Grid 11) := box17503_11_gram1351_rightRows.map Grid.ofRows
private theorem box17503_11_gram1351_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1351_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1351_right := by decide +kernel

private def box17503_11_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1351_left.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8918487a3a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1352_run0 : Option (Grid 11) := box17503_11_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1352_run0_eq : (box17503_11_gram1351_left.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8918487a3a94384a140a1a381a081a251)) = box17503_11_gram1352_run0 := by decide +kernel

private def box17503_11_gram1352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1352_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8))).map Grid.toRows)
private def box17503_11_gram1352_run8 : Option (Grid 11) := box17503_11_gram1352_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1352_run8_eq : (box17503_11_gram1352_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8)) = box17503_11_gram1352_run8 := by decide +kernel

private def box17503_11_gram1352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1352_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a1))).map Grid.toRows)
private def box17503_11_gram1352_run16 : Option (Grid 11) := box17503_11_gram1352_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1352_run16_eq : (box17503_11_gram1352_run8.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a1)) = box17503_11_gram1352_run16 := by decide +kernel

private def box17503_11_gram1352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1352_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1))).map Grid.toRows)
private def box17503_11_gram1352_run24 : Option (Grid 11) := box17503_11_gram1352_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1352_run24_eq : (box17503_11_gram1352_run16.bind (run row17503Orientation.signs 8 0x843043104098905295a892769285725182a021a097a8a94397a1)) = box17503_11_gram1352_run24 := by decide +kernel

private def box17503_11_gram1352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1352_run24.bind (run row17503Orientation.signs 5 0x843043104098905295a8))).map Grid.toRows)
private def box17503_11_gram1352_run32 : Option (Grid 11) := box17503_11_gram1352_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1352_run32_eq : (box17503_11_gram1352_run24.bind (run row17503Orientation.signs 5 0x843043104098905295a8)) = box17503_11_gram1352_run32 := by decide +kernel

private theorem box17503_11_gram1352_run : box17503_11_gram1351_left.bind (run row17503Orientation.signs 37 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8918487a3a94384a140a1a381a081a251) = box17503_11_gram1352_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8918487a3a94384a140a1a381a081a251 box17503_11_gram1352_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8 box17503_11_gram1352_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a1 box17503_11_gram1352_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x843043104098905295a892769285725182a021a097a8a94397a1 box17503_11_gram1352_run24_eq (box17503_11_gram1352_run32_eq))))

def box17503_11_gram1352 : Tree 11 := .close 37 0x843043104098905295a892769285725182a021a097a8a94397a1a25121a095a893a8a943504387a175a154a14381a25121a093a853a851a850a8918487a3a94384a140a1a381a081a251
private theorem box17503_11_gram1352_checked : box17503_11_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1351_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1352_run (by decide +kernel)

private def box17503_11_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1351_right.bind (run row17503Orientation.signs 8 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a94375a14381a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1353_run0 : Option (Grid 11) := box17503_11_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1353_run0_eq : (box17503_11_gram1351_right.bind (run row17503Orientation.signs 8 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a94375a14381a25151a887a384a1a381a081)) = box17503_11_gram1353_run0 := by decide +kernel

private def box17503_11_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1353_run0.bind (run row17503Orientation.signs 8 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a943))).map Grid.toRows)
private def box17503_11_gram1353_run8 : Option (Grid 11) := box17503_11_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1353_run8_eq : (box17503_11_gram1353_run0.bind (run row17503Orientation.signs 8 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a943)) = box17503_11_gram1353_run8 := by decide +kernel

private def box17503_11_gram1353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1353_run8.bind (run row17503Orientation.signs 7 0x82a0a25121a093a8a943a25121a0))).map Grid.toRows)
private def box17503_11_gram1353_run16 : Option (Grid 11) := box17503_11_gram1353_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1353_run16_eq : (box17503_11_gram1353_run8.bind (run row17503Orientation.signs 7 0x82a0a25121a093a8a943a25121a0)) = box17503_11_gram1353_run16 := by decide +kernel

private theorem box17503_11_gram1353_run : box17503_11_gram1351_right.bind (run row17503Orientation.signs 23 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a94375a14381a25151a887a384a1a381a081) = box17503_11_gram1353_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a94375a14381a25151a887a384a1a381a081 box17503_11_gram1353_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a943 box17503_11_gram1353_run8_eq (box17503_11_gram1353_run16_eq))

private def box17503_11_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1353_run16 0 0 8 10 (-55898487950747) false).map Grid.toRows)
private def box17503_11_gram1353_left : Option (Grid 11) := box17503_11_gram1353_leftRows.map Grid.ofRows
private theorem box17503_11_gram1353_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1353_run16 0 0 8 10 (-55898487950747) false = box17503_11_gram1353_left := by decide +kernel

private def box17503_11_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1353_run16 0 0 8 10 (-55898487950747) true).map Grid.toRows)
private def box17503_11_gram1353_right : Option (Grid 11) := box17503_11_gram1353_rightRows.map Grid.ofRows
private theorem box17503_11_gram1353_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1353_run16 0 0 8 10 (-55898487950747) true = box17503_11_gram1353_right := by decide +kernel

private def box17503_11_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1353_left.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a850a8a2859184a94387a184a1a381a081))).map Grid.toRows)
private def box17503_11_gram1354_run0 : Option (Grid 11) := box17503_11_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1354_run0_eq : (box17503_11_gram1353_left.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a850a8a2859184a94387a184a1a381a081)) = box17503_11_gram1354_run0 := by decide +kernel

private def box17503_11_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1354_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a8))).map Grid.toRows)
private def box17503_11_gram1354_run8 : Option (Grid 11) := box17503_11_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1354_run8_eq : (box17503_11_gram1354_run0.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a8)) = box17503_11_gram1354_run8 := by decide +kernel

private def box17503_11_gram1354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1354_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a251725142515031))).map Grid.toRows)
private def box17503_11_gram1354_run16 : Option (Grid 11) := box17503_11_gram1354_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1354_run16_eq : (box17503_11_gram1354_run8.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a251725142515031)) = box17503_11_gram1354_run16 := by decide +kernel

private def box17503_11_gram1354_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1354_run16.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943))).map Grid.toRows)
private def box17503_11_gram1354_run24 : Option (Grid 11) := box17503_11_gram1354_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1354_run24_eq : (box17503_11_gram1354_run16.bind (run row17503Orientation.signs 8 0x5421213051204210321032a921a993a8a2984098927682959285a943)) = box17503_11_gram1354_run24 := by decide +kernel

private def box17503_11_gram1354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1354_run24.bind (run row17503Orientation.signs 6 0x5421213051204210321032a9))).map Grid.toRows)
private def box17503_11_gram1354_run32 : Option (Grid 11) := box17503_11_gram1354_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1354_run32_eq : (box17503_11_gram1354_run24.bind (run row17503Orientation.signs 6 0x5421213051204210321032a9)) = box17503_11_gram1354_run32 := by decide +kernel

private theorem box17503_11_gram1354_run : box17503_11_gram1353_left.bind (run row17503Orientation.signs 38 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a850a8a2859184a94387a184a1a381a081) = box17503_11_gram1354_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a850a8a2859184a94387a184a1a381a081 box17503_11_gram1354_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a8 box17503_11_gram1354_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a251725142515031 box17503_11_gram1354_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x5421213051204210321032a921a993a8a2984098927682959285a943 box17503_11_gram1354_run24_eq (box17503_11_gram1354_run32_eq))))

def box17503_11_gram1354 : Tree 11 := .close 38 0x5421213051204210321032a921a993a8a2984098927682959285a943905254a192a14381a25172514251503182a021a097a895a893a853a891a851a850a8a2859184a94387a184a1a381a081
private theorem box17503_11_gram1354_checked : box17503_11_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1353_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1354_run (by decide +kernel)

private def box17503_11_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1353_right.bind (run row17503Orientation.signs 8 0x82a982a7729692768295a2859285a943725182a021a097a895a893a851a8a28587a3a943a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1355_run0 : Option (Grid 11) := box17503_11_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1355_run0_eq : (box17503_11_gram1353_right.bind (run row17503Orientation.signs 8 0x82a982a7729692768295a2859285a943725182a021a097a895a893a851a8a28587a3a943a381a08182a0)) = box17503_11_gram1355_run0 := by decide +kernel

private def box17503_11_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1355_run0.bind (run row17503Orientation.signs 8 0x82a982a7729692768295a2859285a943725182a021a097a895a8))).map Grid.toRows)
private def box17503_11_gram1355_run8 : Option (Grid 11) := box17503_11_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1355_run8_eq : (box17503_11_gram1355_run0.bind (run row17503Orientation.signs 8 0x82a982a7729692768295a2859285a943725182a021a097a895a8)) = box17503_11_gram1355_run8 := by decide +kernel

private def box17503_11_gram1355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1355_run8.bind (run row17503Orientation.signs 5 0x82a982a7729692768295))).map Grid.toRows)
private def box17503_11_gram1355_run16 : Option (Grid 11) := box17503_11_gram1355_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1355_run16_eq : (box17503_11_gram1355_run8.bind (run row17503Orientation.signs 5 0x82a982a7729692768295)) = box17503_11_gram1355_run16 := by decide +kernel

private theorem box17503_11_gram1355_run : box17503_11_gram1353_right.bind (run row17503Orientation.signs 21 0x82a982a7729692768295a2859285a943725182a021a097a895a893a851a8a28587a3a943a381a08182a0) = box17503_11_gram1355_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x82a982a7729692768295a2859285a943725182a021a097a895a893a851a8a28587a3a943a381a08182a0 box17503_11_gram1355_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x82a982a7729692768295a2859285a943725182a021a097a895a8 box17503_11_gram1355_run8_eq (box17503_11_gram1355_run16_eq))

def box17503_11_gram1355 : Tree 11 := .close 21 0x82a982a7729692768295a2859285a943725182a021a097a895a893a851a8a28587a3a943a381a08182a0
private theorem box17503_11_gram1355_checked : box17503_11_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1353_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1355_run (by decide +kernel)

def box17503_11_gram1353 : Tree 11 := .split 23 0x82a0a25121a093a8a943a25121a093a8a943a25121a0a25121a093a8a94375a14381a25151a887a384a1a381a081 8 10 (-55898487950747) box17503_11_gram1354 box17503_11_gram1355
private theorem box17503_11_gram1353_checked : box17503_11_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1351_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1353_run box17503_11_gram1353_left_eq box17503_11_gram1353_right_eq box17503_11_gram1354_checked box17503_11_gram1355_checked

def box17503_11_gram1351 : Tree 11 := .split 17 0x954393a854a193814381a9419031215053a891a851a850a884a1a3819381a0818031 1 10 (118280064807941) box17503_11_gram1352 box17503_11_gram1353
private theorem box17503_11_gram1351_checked : box17503_11_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1347_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1351_run box17503_11_gram1351_left_eq box17503_11_gram1351_right_eq box17503_11_gram1352_checked box17503_11_gram1353_checked

def box17503_11_gram1347 : Tree 11 := .split 1 0x91a8 1 8 (187267179800668) box17503_11_gram1348 box17503_11_gram1351
private theorem box17503_11_gram1347_checked : box17503_11_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1335_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1347_run box17503_11_gram1347_left_eq box17503_11_gram1347_right_eq box17503_11_gram1348_checked box17503_11_gram1351_checked

def box17503_11_gram1335 : Tree 11 := .split 1 0x51a4 8 10 (-62136645636466) box17503_11_gram1336 box17503_11_gram1347
theorem box17503_11_gram1335_checked : box17503_11_gram1335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1335_run box17503_11_gram1335_left_eq box17503_11_gram1335_right_eq box17503_11_gram1336_checked box17503_11_gram1347_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
