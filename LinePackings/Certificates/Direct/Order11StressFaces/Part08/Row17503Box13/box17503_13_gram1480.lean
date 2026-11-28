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
private theorem box17503_13_gram1480_run : box17503_13_gram1479_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram1479_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram1479_left

private def box17503_13_gram1480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_left 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1480_left : Option (Grid 11) := box17503_13_gram1480_leftRows.map Grid.ofRows
private theorem box17503_13_gram1480_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_left 0 0 1 10 (113591201807175) false = box17503_13_gram1480_left := by decide +kernel

private def box17503_13_gram1480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1479_left 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1480_right : Option (Grid 11) := box17503_13_gram1480_rightRows.map Grid.ofRows
private theorem box17503_13_gram1480_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1479_left 0 0 1 10 (113591201807175) true = box17503_13_gram1480_right := by decide +kernel

private def box17503_13_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1480_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_13_gram1481_run0 : Option (Grid 11) := box17503_13_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1481_run0_eq : (box17503_13_gram1480_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_13_gram1481_run0 := by decide +kernel

private theorem box17503_13_gram1481_run : box17503_13_gram1480_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_13_gram1481_run0 :=
  box17503_13_gram1481_run0_eq

private def box17503_13_gram1481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1481_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1481_left : Option (Grid 11) := box17503_13_gram1481_leftRows.map Grid.ofRows
private theorem box17503_13_gram1481_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1481_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1481_left := by decide +kernel

private def box17503_13_gram1481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1481_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1481_right : Option (Grid 11) := box17503_13_gram1481_rightRows.map Grid.ofRows
private theorem box17503_13_gram1481_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1481_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1481_right := by decide +kernel

private def box17503_13_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1481_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a04381a25151a884a1a0818031))).map Grid.toRows)
private def box17503_13_gram1482_run0 : Option (Grid 11) := box17503_13_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1482_run0_eq : (box17503_13_gram1481_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a04381a25151a884a1a0818031)) = box17503_13_gram1482_run0 := by decide +kernel

private def box17503_13_gram1482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1482_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1482_run8 : Option (Grid 11) := box17503_13_gram1482_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1482_run8_eq : (box17503_13_gram1482_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_13_gram1482_run8 := by decide +kernel

private def box17503_13_gram1482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1482_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1482_run16 : Option (Grid 11) := box17503_13_gram1482_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1482_run16_eq : (box17503_13_gram1482_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_13_gram1482_run16 := by decide +kernel

private theorem box17503_13_gram1482_run : box17503_13_gram1481_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a04381a25151a884a1a0818031) = box17503_13_gram1482_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a04381a25151a884a1a0818031 box17503_13_gram1482_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_13_gram1482_run8_eq (box17503_13_gram1482_run16_eq))

private def box17503_13_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1482_run16 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1482_left : Option (Grid 11) := box17503_13_gram1482_leftRows.map Grid.ofRows
private theorem box17503_13_gram1482_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1482_run16 0 0 1 10 (107402298732381) false = box17503_13_gram1482_left := by decide +kernel

private def box17503_13_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1482_run16 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1482_right : Option (Grid 11) := box17503_13_gram1482_rightRows.map Grid.ofRows
private theorem box17503_13_gram1482_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1482_run16 0 0 1 10 (107402298732381) true = box17503_13_gram1482_right := by decide +kernel

private def box17503_13_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1482_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725182a021a053a851a89384918475a184a1a381a081))).map Grid.toRows)
private def box17503_13_gram1483_run0 : Option (Grid 11) := box17503_13_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1483_run0_eq : (box17503_13_gram1482_left.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725182a021a053a851a89384918475a184a1a381a081)) = box17503_13_gram1483_run0 := by decide +kernel

private def box17503_13_gram1483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1483_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725182a021a0))).map Grid.toRows)
private def box17503_13_gram1483_run8 : Option (Grid 11) := box17503_13_gram1483_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1483_run8_eq : (box17503_13_gram1483_run0.bind (run row17503Orientation.signs 8 0x92769285954397a154a1a981725182a021a0)) = box17503_13_gram1483_run8 := by decide +kernel

private def box17503_13_gram1483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1483_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_13_gram1483_run16 : Option (Grid 11) := box17503_13_gram1483_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1483_run16_eq : (box17503_13_gram1483_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_13_gram1483_run16 := by decide +kernel

private theorem box17503_13_gram1483_run : box17503_13_gram1482_left.bind (run row17503Orientation.signs 17 0x92769285954397a154a1a981725182a021a053a851a89384918475a184a1a381a081) = box17503_13_gram1483_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x92769285954397a154a1a981725182a021a053a851a89384918475a184a1a381a081 box17503_13_gram1483_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954397a154a1a981725182a021a0 box17503_13_gram1483_run8_eq (box17503_13_gram1483_run16_eq))

def box17503_13_gram1483 : Tree 11 := .close 17 0x92769285954397a154a1a981725182a021a053a851a89384918475a184a1a381a081
private theorem box17503_13_gram1483_checked : box17503_13_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1482_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1483_run (by decide +kernel)

private def box17503_13_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1482_right.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a851a850a8918475a184a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram1484_run0 : Option (Grid 11) := box17503_13_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1484_run0_eq : (box17503_13_gram1482_right.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a851a850a8918475a184a154a1a381a081)) = box17503_13_gram1484_run0 := by decide +kernel

private def box17503_13_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1484_run0.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a8))).map Grid.toRows)
private def box17503_13_gram1484_run8 : Option (Grid 11) := box17503_13_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1484_run8_eq : (box17503_13_gram1484_run0.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a8)) = box17503_13_gram1484_run8 := by decide +kernel

private def box17503_13_gram1484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1484_run8.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a1))).map Grid.toRows)
private def box17503_13_gram1484_run16 : Option (Grid 11) := box17503_13_gram1484_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1484_run16_eq : (box17503_13_gram1484_run8.bind (run row17503Orientation.signs 8 0x5421512021a9429821a772969276a94397a154a1)) = box17503_13_gram1484_run16 := by decide +kernel

private def box17503_13_gram1484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1484_run16.bind (run row17503Orientation.signs 2 0x54215120))).map Grid.toRows)
private def box17503_13_gram1484_run24 : Option (Grid 11) := box17503_13_gram1484_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1484_run24_eq : (box17503_13_gram1484_run16.bind (run row17503Orientation.signs 2 0x54215120)) = box17503_13_gram1484_run24 := by decide +kernel

private theorem box17503_13_gram1484_run : box17503_13_gram1482_right.bind (run row17503Orientation.signs 26 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a851a850a8918475a184a154a1a381a081) = box17503_13_gram1484_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a851a850a8918475a184a154a1a381a081 box17503_13_gram1484_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a8 box17503_13_gram1484_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x5421512021a9429821a772969276a94397a154a1 box17503_13_gram1484_run16_eq (box17503_13_gram1484_run24_eq)))

def box17503_13_gram1484 : Tree 11 := .close 26 0x5421512021a9429821a772969276a94397a154a192a19381438172514251a94121a091a851a850a8918475a184a154a1a381a081
private theorem box17503_13_gram1484_checked : box17503_13_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1482_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1484_run (by decide +kernel)

def box17503_13_gram1482 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a04381a25151a884a1a0818031 1 10 (107402298732381) box17503_13_gram1483 box17503_13_gram1484
private theorem box17503_13_gram1482_checked : box17503_13_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1481_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1482_run box17503_13_gram1482_left_eq box17503_13_gram1482_right_eq box17503_13_gram1483_checked box17503_13_gram1484_checked

private def box17503_13_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1481_right.bind (run row17503Orientation.signs 8 0x90a1a9419031215091a851a850a8938484a14381a0818031))).map Grid.toRows)
private def box17503_13_gram1485_run0 : Option (Grid 11) := box17503_13_gram1485_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1485_run0_eq : (box17503_13_gram1481_right.bind (run row17503Orientation.signs 8 0x90a1a9419031215091a851a850a8938484a14381a0818031)) = box17503_13_gram1485_run0 := by decide +kernel

private def box17503_13_gram1485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1485_run0.bind (run row17503Orientation.signs 4 0x90a1a94190312150))).map Grid.toRows)
private def box17503_13_gram1485_run8 : Option (Grid 11) := box17503_13_gram1485_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1485_run8_eq : (box17503_13_gram1485_run0.bind (run row17503Orientation.signs 4 0x90a1a94190312150)) = box17503_13_gram1485_run8 := by decide +kernel

private theorem box17503_13_gram1485_run : box17503_13_gram1481_right.bind (run row17503Orientation.signs 12 0x90a1a9419031215091a851a850a8938484a14381a0818031) = box17503_13_gram1485_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x90a1a9419031215091a851a850a8938484a14381a0818031 box17503_13_gram1485_run0_eq (box17503_13_gram1485_run8_eq)

private def box17503_13_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1485_run8 0 0 1 10 (107402298732381) false).map Grid.toRows)
private def box17503_13_gram1485_left : Option (Grid 11) := box17503_13_gram1485_leftRows.map Grid.ofRows
private theorem box17503_13_gram1485_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1485_run8 0 0 1 10 (107402298732381) false = box17503_13_gram1485_left := by decide +kernel

private def box17503_13_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1485_run8 0 0 1 10 (107402298732381) true).map Grid.toRows)
private def box17503_13_gram1485_right : Option (Grid 11) := box17503_13_gram1485_rightRows.map Grid.ofRows
private theorem box17503_13_gram1485_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1485_run8 0 0 1 10 (107402298732381) true = box17503_13_gram1485_right := by decide +kernel

private def box17503_13_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1485_left.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a851a89384918484a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1486_run0 : Option (Grid 11) := box17503_13_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run0_eq : (box17503_13_gram1485_left.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a851a89384918484a140a1a381a081a251)) = box17503_13_gram1486_run0 := by decide +kernel

private def box17503_13_gram1486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run0.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a8))).map Grid.toRows)
private def box17503_13_gram1486_run8 : Option (Grid 11) := box17503_13_gram1486_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run8_eq : (box17503_13_gram1486_run0.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a8)) = box17503_13_gram1486_run8 := by decide +kernel

private def box17503_13_gram1486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run8.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a8))).map Grid.toRows)
private def box17503_13_gram1486_run16 : Option (Grid 11) := box17503_13_gram1486_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run16_eq : (box17503_13_gram1486_run8.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a8)) = box17503_13_gram1486_run16 := by decide +kernel

private def box17503_13_gram1486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run16.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a0))).map Grid.toRows)
private def box17503_13_gram1486_run24 : Option (Grid 11) := box17503_13_gram1486_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run24_eq : (box17503_13_gram1486_run16.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a0)) = box17503_13_gram1486_run24 := by decide +kernel

private def box17503_13_gram1486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run24.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084))).map Grid.toRows)
private def box17503_13_gram1486_run32 : Option (Grid 11) := box17503_13_gram1486_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run32_eq : (box17503_13_gram1486_run24.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084)) = box17503_13_gram1486_run32 := by decide +kernel

private def box17503_13_gram1486_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run32.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380))).map Grid.toRows)
private def box17503_13_gram1486_run40 : Option (Grid 11) := box17503_13_gram1486_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run40_eq : (box17503_13_gram1486_run32.bind (run row17503Orientation.signs 8 0x6073639270926092937290726072976297a192a170a1a2517251a0419380)) = box17503_13_gram1486_run40 := by decide +kernel

private def box17503_13_gram1486_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1486_run40.bind (run row17503Orientation.signs 7 0x6073639270926092937290726072))).map Grid.toRows)
private def box17503_13_gram1486_run48 : Option (Grid 11) := box17503_13_gram1486_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1486_run48_eq : (box17503_13_gram1486_run40.bind (run row17503Orientation.signs 7 0x6073639270926092937290726072)) = box17503_13_gram1486_run48 := by decide +kernel

private theorem box17503_13_gram1486_run : box17503_13_gram1485_left.bind (run row17503Orientation.signs 55 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a851a89384918484a140a1a381a081a251) = box17503_13_gram1486_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a851a89384918484a140a1a381a081a251 box17503_13_gram1486_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a8 box17503_13_gram1486_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a8 box17503_13_gram1486_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a0 box17503_13_gram1486_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084 box17503_13_gram1486_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x6073639270926092937290726072976297a192a170a1a2517251a0419380 box17503_13_gram1486_run40_eq (box17503_13_gram1486_run48_eq))))))

def box17503_13_gram1486 : Tree 11 := .close 55 0x6073639270926092937290726072976297a192a170a1a2517251a0419380a9402130321040987296927632949084905292a142a1a25172514251502121a09276a251725121a09543a25121a093a897a175a154a14381a251a94121a053a851a89384918484a140a1a381a081a251
private theorem box17503_13_gram1486_checked : box17503_13_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1485_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1486_run (by decide +kernel)

private def box17503_13_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1485_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a887a3a381a081))).map Grid.toRows)
private def box17503_13_gram1487_run0 : Option (Grid 11) := box17503_13_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1487_run0_eq : (box17503_13_gram1485_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a887a3a381a081)) = box17503_13_gram1487_run0 := by decide +kernel

private def box17503_13_gram1487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1487_run0.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram1487_run8 : Option (Grid 11) := box17503_13_gram1487_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1487_run8_eq : (box17503_13_gram1487_run0.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram1487_run8 := by decide +kernel

private theorem box17503_13_gram1487_run : box17503_13_gram1485_right.bind (run row17503Orientation.signs 10 0xa25121a0a25121a075a1a25151a887a3a381a081) = box17503_13_gram1487_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25121a075a1a25151a887a3a381a081 box17503_13_gram1487_run0_eq (box17503_13_gram1487_run8_eq)

private def box17503_13_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1487_run8 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1487_left : Option (Grid 11) := box17503_13_gram1487_leftRows.map Grid.ofRows
private theorem box17503_13_gram1487_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1487_run8 0 0 8 10 (-70268880283622) false = box17503_13_gram1487_left := by decide +kernel

private def box17503_13_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1487_run8 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1487_right : Option (Grid 11) := box17503_13_gram1487_rightRows.map Grid.ofRows
private theorem box17503_13_gram1487_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1487_run8 0 0 8 10 (-70268880283622) true = box17503_13_gram1487_right := by decide +kernel

private def box17503_13_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1487_left.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a851a8918487a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1488_run0 : Option (Grid 11) := box17503_13_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1488_run0_eq : (box17503_13_gram1487_left.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a851a8918487a184a1a381a081a25121a0)) = box17503_13_gram1488_run0 := by decide +kernel

private def box17503_13_gram1488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1488_run0.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a8))).map Grid.toRows)
private def box17503_13_gram1488_run8 : Option (Grid 11) := box17503_13_gram1488_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1488_run8_eq : (box17503_13_gram1488_run0.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a8)) = box17503_13_gram1488_run8 := by decide +kernel

private def box17503_13_gram1488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1488_run8.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a8))).map Grid.toRows)
private def box17503_13_gram1488_run16 : Option (Grid 11) := box17503_13_gram1488_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1488_run16_eq : (box17503_13_gram1488_run8.bind (run row17503Orientation.signs 8 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a8)) = box17503_13_gram1488_run16 := by decide +kernel

private def box17503_13_gram1488_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1488_run16.bind (run row17503Orientation.signs 7 0x439242a12130321032a921a993a8))).map Grid.toRows)
private def box17503_13_gram1488_run24 : Option (Grid 11) := box17503_13_gram1488_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1488_run24_eq : (box17503_13_gram1488_run16.bind (run row17503Orientation.signs 7 0x439242a12130321032a921a993a8)) = box17503_13_gram1488_run24 := by decide +kernel

private theorem box17503_13_gram1488_run : box17503_13_gram1487_left.bind (run row17503Orientation.signs 31 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a851a8918487a184a1a381a081a25121a0) = box17503_13_gram1488_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a851a8918487a184a1a381a081a25121a0 box17503_13_gram1488_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a8 box17503_13_gram1488_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a8 box17503_13_gram1488_run16_eq (box17503_13_gram1488_run24_eq)))

def box17503_13_gram1488 : Tree 11 := .close 31 0x439242a12130321032a921a993a89276a943a2517251425121a097a893a875a154a192a14381a251a94121a091a851a8918487a184a1a381a081a25121a0
private theorem box17503_13_gram1488_checked : box17503_13_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1487_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1488_run (by decide +kernel)

private def box17503_13_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1487_right.bind (run row17503Orientation.signs 8 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a091a851a8918484a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1489_run0 : Option (Grid 11) := box17503_13_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1489_run0_eq : (box17503_13_gram1487_right.bind (run row17503Orientation.signs 8 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a091a851a8918484a1a381a081a25121a0)) = box17503_13_gram1489_run0 := by decide +kernel

private def box17503_13_gram1489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1489_run0.bind (run row17503Orientation.signs 8 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a0))).map Grid.toRows)
private def box17503_13_gram1489_run8 : Option (Grid 11) := box17503_13_gram1489_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1489_run8_eq : (box17503_13_gram1489_run0.bind (run row17503Orientation.signs 8 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a0)) = box17503_13_gram1489_run8 := by decide +kernel

private def box17503_13_gram1489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1489_run8.bind (run row17503Orientation.signs 7 0x4392425121a0321021a993a89276))).map Grid.toRows)
private def box17503_13_gram1489_run16 : Option (Grid 11) := box17503_13_gram1489_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1489_run16_eq : (box17503_13_gram1489_run8.bind (run row17503Orientation.signs 7 0x4392425121a0321021a993a89276)) = box17503_13_gram1489_run16 := by decide +kernel

private theorem box17503_13_gram1489_run : box17503_13_gram1487_right.bind (run row17503Orientation.signs 23 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a091a851a8918484a1a381a081a25121a0) = box17503_13_gram1489_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a091a851a8918484a1a381a081a25121a0 box17503_13_gram1489_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a0 box17503_13_gram1489_run8_eq (box17503_13_gram1489_run16_eq))

def box17503_13_gram1489 : Tree 11 := .close 23 0x4392425121a0321021a993a8927697a154a192a14381a2517251a94121a091a851a8918484a1a381a081a25121a0
private theorem box17503_13_gram1489_checked : box17503_13_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1487_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1489_run (by decide +kernel)

def box17503_13_gram1487 : Tree 11 := .split 10 0xa25121a0a25121a075a1a25151a887a3a381a081 8 10 (-70268880283622) box17503_13_gram1488 box17503_13_gram1489
private theorem box17503_13_gram1487_checked : box17503_13_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1485_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1487_run box17503_13_gram1487_left_eq box17503_13_gram1487_right_eq box17503_13_gram1488_checked box17503_13_gram1489_checked

def box17503_13_gram1485 : Tree 11 := .split 12 0x90a1a9419031215091a851a850a8938484a14381a0818031 1 10 (107402298732381) box17503_13_gram1486 box17503_13_gram1487
private theorem box17503_13_gram1485_checked : box17503_13_gram1485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1481_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1485_run box17503_13_gram1485_left_eq box17503_13_gram1485_right_eq box17503_13_gram1486_checked box17503_13_gram1487_checked

def box17503_13_gram1481 : Tree 11 := .split 2 0xa083a381 1 8 (188213684013902) box17503_13_gram1482 box17503_13_gram1485
private theorem box17503_13_gram1481_checked : box17503_13_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1480_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1481_run box17503_13_gram1481_left_eq box17503_13_gram1481_right_eq box17503_13_gram1482_checked box17503_13_gram1485_checked

private def box17503_13_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1480_right.bind (run row17503Orientation.signs 3 0xa94191a891a4))).map Grid.toRows)
private def box17503_13_gram1490_run0 : Option (Grid 11) := box17503_13_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1490_run0_eq : (box17503_13_gram1480_right.bind (run row17503Orientation.signs 3 0xa94191a891a4)) = box17503_13_gram1490_run0 := by decide +kernel

private theorem box17503_13_gram1490_run : box17503_13_gram1480_right.bind (run row17503Orientation.signs 3 0xa94191a891a4) = box17503_13_gram1490_run0 :=
  box17503_13_gram1490_run0_eq

private def box17503_13_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1490_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1490_left : Option (Grid 11) := box17503_13_gram1490_leftRows.map Grid.ofRows
private theorem box17503_13_gram1490_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1490_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1490_left := by decide +kernel

private def box17503_13_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1490_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1490_right : Option (Grid 11) := box17503_13_gram1490_rightRows.map Grid.ofRows
private theorem box17503_13_gram1490_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1490_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1490_right := by decide +kernel

private def box17503_13_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1490_left.bind (run row17503Orientation.signs 8 0x215050a84381a081903151a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_13_gram1491_run0 : Option (Grid 11) := box17503_13_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1491_run0_eq : (box17503_13_gram1490_left.bind (run row17503Orientation.signs 8 0x215050a84381a081903151a8a08384a1a38193818031)) = box17503_13_gram1491_run0 := by decide +kernel

private def box17503_13_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1491_run0.bind (run row17503Orientation.signs 3 0x215050a84381))).map Grid.toRows)
private def box17503_13_gram1491_run8 : Option (Grid 11) := box17503_13_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1491_run8_eq : (box17503_13_gram1491_run0.bind (run row17503Orientation.signs 3 0x215050a84381)) = box17503_13_gram1491_run8 := by decide +kernel

private theorem box17503_13_gram1491_run : box17503_13_gram1490_left.bind (run row17503Orientation.signs 11 0x215050a84381a081903151a8a08384a1a38193818031) = box17503_13_gram1491_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x215050a84381a081903151a8a08384a1a38193818031 box17503_13_gram1491_run0_eq (box17503_13_gram1491_run8_eq)

private def box17503_13_gram1491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1491_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1491_left : Option (Grid 11) := box17503_13_gram1491_leftRows.map Grid.ofRows
private theorem box17503_13_gram1491_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1491_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1491_left := by decide +kernel

private def box17503_13_gram1491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1491_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1491_right : Option (Grid 11) := box17503_13_gram1491_rightRows.map Grid.ofRows
private theorem box17503_13_gram1491_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1491_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1491_right := by decide +kernel

private def box17503_13_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1491_left.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a850a89184a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram1492_run0 : Option (Grid 11) := box17503_13_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run0_eq : (box17503_13_gram1491_left.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a850a89184a94384a140a1a381a081a251)) = box17503_13_gram1492_run0 := by decide +kernel

private def box17503_13_gram1492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run0.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a8))).map Grid.toRows)
private def box17503_13_gram1492_run8 : Option (Grid 11) := box17503_13_gram1492_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run8_eq : (box17503_13_gram1492_run0.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a8)) = box17503_13_gram1492_run8 := by decide +kernel

private def box17503_13_gram1492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run8.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a94395435043))).map Grid.toRows)
private def box17503_13_gram1492_run16 : Option (Grid 11) := box17503_13_gram1492_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run16_eq : (box17503_13_gram1492_run8.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a94395435043)) = box17503_13_gram1492_run16 := by decide +kernel

private def box17503_13_gram1492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run16.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a0))).map Grid.toRows)
private def box17503_13_gram1492_run24 : Option (Grid 11) := box17503_13_gram1492_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run24_eq : (box17503_13_gram1492_run16.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a0)) = box17503_13_gram1492_run24 := by decide +kernel

private def box17503_13_gram1492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run24.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1))).map Grid.toRows)
private def box17503_13_gram1492_run32 : Option (Grid 11) := box17503_13_gram1492_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run32_eq : (box17503_13_gram1492_run24.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1)) = box17503_13_gram1492_run32 := by decide +kernel

private def box17503_13_gram1492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run32.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1))).map Grid.toRows)
private def box17503_13_gram1492_run40 : Option (Grid 11) := box17503_13_gram1492_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run40_eq : (box17503_13_gram1492_run32.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1)) = box17503_13_gram1492_run40 := by decide +kernel

private def box17503_13_gram1492_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run40.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098))).map Grid.toRows)
private def box17503_13_gram1492_run48 : Option (Grid 11) := box17503_13_gram1492_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run48_eq : (box17503_13_gram1492_run40.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098)) = box17503_13_gram1492_run48 := by decide +kernel

private def box17503_13_gram1492_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1492_run48.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a1))).map Grid.toRows)
private def box17503_13_gram1492_run56 : Option (Grid 11) := box17503_13_gram1492_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1492_run56_eq : (box17503_13_gram1492_run48.bind (run row17503Orientation.signs 8 0x907390a2a0927092976297a192a190a1)) = box17503_13_gram1492_run56 := by decide +kernel

private theorem box17503_13_gram1492_run : box17503_13_gram1491_left.bind (run row17503Orientation.signs 64 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a850a89184a94384a140a1a381a081a251) = box17503_13_gram1492_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a850a89184a94384a140a1a381a081a251 box17503_13_gram1492_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a8 box17503_13_gram1492_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a94395435043 box17503_13_gram1492_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a0 box17503_13_gram1492_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1 box17503_13_gram1492_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1 box17503_13_gram1492_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098 box17503_13_gram1492_run48_eq (box17503_13_gram1492_run56_eq)))))))

def box17503_13_gram1492 : Tree 11 := .close 64 0x907390a2a0927092976297a192a190a170a19381a271a941a041a98091804098729692769184908491729762905292a1725121a0849072969276a285905292a1725182a021a09276a28597a1725182a021a0a285a94382a093a8a9439543504375a154a14381a25121a093a853a851a850a89184a94384a140a1a381a081a251
private theorem box17503_13_gram1492_checked : box17503_13_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1491_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1492_run (by decide +kernel)

private def box17503_13_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1491_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943954375a154a14381a25153a851a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1493_run0 : Option (Grid 11) := box17503_13_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1493_run0_eq : (box17503_13_gram1491_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943954375a154a14381a25153a851a884a1a381a081)) = box17503_13_gram1493_run0 := by decide +kernel

private def box17503_13_gram1493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1493_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943954375a1))).map Grid.toRows)
private def box17503_13_gram1493_run8 : Option (Grid 11) := box17503_13_gram1493_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1493_run8_eq : (box17503_13_gram1493_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943954375a1)) = box17503_13_gram1493_run8 := by decide +kernel

private def box17503_13_gram1493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1493_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram1493_run16 : Option (Grid 11) := box17503_13_gram1493_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1493_run16_eq : (box17503_13_gram1493_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram1493_run16 := by decide +kernel

private theorem box17503_13_gram1493_run : box17503_13_gram1491_right.bind (run row17503Orientation.signs 18 0xa25121a093a8a943a25121a093a8a943954375a154a14381a25153a851a884a1a381a081) = box17503_13_gram1493_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a093a8a943a25121a093a8a943954375a154a14381a25153a851a884a1a381a081 box17503_13_gram1493_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a093a8a943a25121a093a8a943954375a1 box17503_13_gram1493_run8_eq (box17503_13_gram1493_run16_eq))

private def box17503_13_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1493_run16 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1493_left : Option (Grid 11) := box17503_13_gram1493_leftRows.map Grid.ofRows
private theorem box17503_13_gram1493_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1493_run16 0 0 8 10 (-70268880283622) false = box17503_13_gram1493_left := by decide +kernel

private def box17503_13_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1493_run16 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1493_right : Option (Grid 11) := box17503_13_gram1493_rightRows.map Grid.ofRows
private theorem box17503_13_gram1493_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1493_run16 0 0 8 10 (-70268880283622) true = box17503_13_gram1493_right := by decide +kernel

private def box17503_13_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1493_left.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a8918487a3a94387a184a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1494_run0 : Option (Grid 11) := box17503_13_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1494_run0_eq : (box17503_13_gram1493_left.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a8918487a3a94387a184a1a381a081a25121a0)) = box17503_13_gram1494_run0 := by decide +kernel

private def box17503_13_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1494_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a89184))).map Grid.toRows)
private def box17503_13_gram1494_run8 : Option (Grid 11) := box17503_13_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1494_run8_eq : (box17503_13_gram1494_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a89184)) = box17503_13_gram1494_run8 := by decide +kernel

private def box17503_13_gram1494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1494_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a25172514251))).map Grid.toRows)
private def box17503_13_gram1494_run16 : Option (Grid 11) := box17503_13_gram1494_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1494_run16_eq : (box17503_13_gram1494_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a25172514251)) = box17503_13_gram1494_run16 := by decide +kernel

private def box17503_13_gram1494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1494_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a842989276))).map Grid.toRows)
private def box17503_13_gram1494_run24 : Option (Grid 11) := box17503_13_gram1494_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1494_run24_eq : (box17503_13_gram1494_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a121a0321093a842989276)) = box17503_13_gram1494_run24 := by decide +kernel

private def box17503_13_gram1494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1494_run24.bind (run row17503Orientation.signs 2 0x32103254))).map Grid.toRows)
private def box17503_13_gram1494_run32 : Option (Grid 11) := box17503_13_gram1494_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1494_run32_eq : (box17503_13_gram1494_run24.bind (run row17503Orientation.signs 2 0x32103254)) = box17503_13_gram1494_run32 := by decide +kernel

private theorem box17503_13_gram1494_run : box17503_13_gram1493_left.bind (run row17503Orientation.signs 34 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a8918487a3a94387a184a1a381a081a25121a0) = box17503_13_gram1494_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a8918487a3a94387a184a1a381a081a25121a0 box17503_13_gram1494_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a89184 box17503_13_gram1494_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a25172514251 box17503_13_gram1494_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032542154429392a121a0321093a842989276 box17503_13_gram1494_run24_eq (box17503_13_gram1494_run32_eq))))

def box17503_13_gram1494 : Tree 11 := .close 34 0x321032542154429392a121a0321093a8429892768295a94354a192a14381a2517251425182a021a097a895a853a891a851a8918487a3a94387a184a1a381a081a25121a0
private theorem box17503_13_gram1494_checked : box17503_13_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1493_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1494_run (by decide +kernel)

private def box17503_13_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1493_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8a285918487a3a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1495_run0 : Option (Grid 11) := box17503_13_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1495_run0_eq : (box17503_13_gram1493_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8a285918487a3a94384a1a381a08182a0)) = box17503_13_gram1495_run0 := by decide +kernel

private def box17503_13_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1495_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8))).map Grid.toRows)
private def box17503_13_gram1495_run8 : Option (Grid 11) := box17503_13_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1495_run8_eq : (box17503_13_gram1495_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8)) = box17503_13_gram1495_run8 := by decide +kernel

private def box17503_13_gram1495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1495_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295))).map Grid.toRows)
private def box17503_13_gram1495_run16 : Option (Grid 11) := box17503_13_gram1495_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1495_run16_eq : (box17503_13_gram1495_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29882a7729692768295)) = box17503_13_gram1495_run16 := by decide +kernel

private def box17503_13_gram1495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1495_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1495_run24 : Option (Grid 11) := box17503_13_gram1495_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1495_run24_eq : (box17503_13_gram1495_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1495_run24 := by decide +kernel

private theorem box17503_13_gram1495_run : box17503_13_gram1493_right.bind (run row17503Orientation.signs 25 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8a285918487a3a94384a1a381a08182a0) = box17503_13_gram1495_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8a285918487a3a94384a1a381a08182a0 box17503_13_gram1495_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8 box17503_13_gram1495_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a29882a7729692768295 box17503_13_gram1495_run16_eq (box17503_13_gram1495_run24_eq)))

def box17503_13_gram1495 : Tree 11 := .close 25 0x321032a921a993a8a29882a7729692768295a2859285725182a021a097a895a851a8a285918487a3a94384a1a381a08182a0
private theorem box17503_13_gram1495_checked : box17503_13_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1493_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1495_run (by decide +kernel)

def box17503_13_gram1493 : Tree 11 := .split 18 0xa25121a093a8a943a25121a093a8a943954375a154a14381a25153a851a884a1a381a081 8 10 (-70268880283622) box17503_13_gram1494 box17503_13_gram1495
private theorem box17503_13_gram1493_checked : box17503_13_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1491_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1493_run box17503_13_gram1493_left_eq box17503_13_gram1493_right_eq box17503_13_gram1494_checked box17503_13_gram1495_checked

def box17503_13_gram1491 : Tree 11 := .split 11 0x215050a84381a081903151a8a08384a1a38193818031 1 10 (119780104881968) box17503_13_gram1492 box17503_13_gram1493
private theorem box17503_13_gram1491_checked : box17503_13_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1490_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1491_run box17503_13_gram1491_left_eq box17503_13_gram1491_right_eq box17503_13_gram1492_checked box17503_13_gram1493_checked

private def box17503_13_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1490_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_13_gram1496_run0 : Option (Grid 11) := box17503_13_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1496_run0_eq : (box17503_13_gram1490_right.bind (run row17503Orientation.signs 8 0x954354a19381438153a891a851a884a1a3818031)) = box17503_13_gram1496_run0 := by decide +kernel

private def box17503_13_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1496_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_13_gram1496_run8 : Option (Grid 11) := box17503_13_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1496_run8_eq : (box17503_13_gram1496_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_13_gram1496_run8 := by decide +kernel

private theorem box17503_13_gram1496_run : box17503_13_gram1490_right.bind (run row17503Orientation.signs 10 0x954354a19381438153a891a851a884a1a3818031) = box17503_13_gram1496_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a19381438153a891a851a884a1a3818031 box17503_13_gram1496_run0_eq (box17503_13_gram1496_run8_eq)

private def box17503_13_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1496_run8 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram1496_left : Option (Grid 11) := box17503_13_gram1496_leftRows.map Grid.ofRows
private theorem box17503_13_gram1496_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1496_run8 0 0 1 10 (119780104881968) false = box17503_13_gram1496_left := by decide +kernel

private def box17503_13_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1496_run8 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram1496_right : Option (Grid 11) := box17503_13_gram1496_rightRows.map Grid.ofRows
private theorem box17503_13_gram1496_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1496_run8 0 0 1 10 (119780104881968) true = box17503_13_gram1496_right := by decide +kernel

private def box17503_13_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1496_left.bind (run row17503Orientation.signs 4 0xa25151a8a081a031))).map Grid.toRows)
private def box17503_13_gram1497_run0 : Option (Grid 11) := box17503_13_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1497_run0_eq : (box17503_13_gram1496_left.bind (run row17503Orientation.signs 4 0xa25151a8a081a031)) = box17503_13_gram1497_run0 := by decide +kernel

private theorem box17503_13_gram1497_run : box17503_13_gram1496_left.bind (run row17503Orientation.signs 4 0xa25151a8a081a031) = box17503_13_gram1497_run0 :=
  box17503_13_gram1497_run0_eq

private def box17503_13_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1497_run0 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1497_left : Option (Grid 11) := box17503_13_gram1497_leftRows.map Grid.ofRows
private theorem box17503_13_gram1497_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1497_run0 0 0 8 10 (-70268880283622) false = box17503_13_gram1497_left := by decide +kernel

private def box17503_13_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1497_run0 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1497_right : Option (Grid 11) := box17503_13_gram1497_rightRows.map Grid.ofRows
private theorem box17503_13_gram1497_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1497_run0 0 0 8 10 (-70268880283622) true = box17503_13_gram1497_right := by decide +kernel

private def box17503_13_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1497_left.bind (run row17503Orientation.signs 8 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a94121a091a851a884a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1498_run0 : Option (Grid 11) := box17503_13_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1498_run0_eq : (box17503_13_gram1497_left.bind (run row17503Orientation.signs 8 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a94121a091a851a884a1a381a081a25121a0)) = box17503_13_gram1498_run0 := by decide +kernel

private def box17503_13_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1498_run0.bind (run row17503Orientation.signs 8 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a941))).map Grid.toRows)
private def box17503_13_gram1498_run8 : Option (Grid 11) := box17503_13_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1498_run8_eq : (box17503_13_gram1498_run0.bind (run row17503Orientation.signs 8 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a941)) = box17503_13_gram1498_run8 := by decide +kernel

private def box17503_13_gram1498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1498_run8.bind (run row17503Orientation.signs 7 0x93a88295a94392a1a25121a095a8))).map Grid.toRows)
private def box17503_13_gram1498_run16 : Option (Grid 11) := box17503_13_gram1498_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1498_run16_eq : (box17503_13_gram1498_run8.bind (run row17503Orientation.signs 7 0x93a88295a94392a1a25121a095a8)) = box17503_13_gram1498_run16 := by decide +kernel

private theorem box17503_13_gram1498_run : box17503_13_gram1497_left.bind (run row17503Orientation.signs 23 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a94121a091a851a884a1a381a081a25121a0) = box17503_13_gram1498_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a94121a091a851a884a1a381a081a25121a0 box17503_13_gram1498_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a941 box17503_13_gram1498_run8_eq (box17503_13_gram1498_run16_eq))

private def box17503_13_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1498_run16 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1498_left : Option (Grid 11) := box17503_13_gram1498_leftRows.map Grid.ofRows
private theorem box17503_13_gram1498_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1498_run16 0 0 1 8 (194224764434094) false = box17503_13_gram1498_left := by decide +kernel

private def box17503_13_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1498_run16 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1498_right : Option (Grid 11) := box17503_13_gram1498_rightRows.map Grid.ofRows
private theorem box17503_13_gram1498_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1498_run16 0 0 1 8 (194224764434094) true = box17503_13_gram1498_right := by decide +kernel

private def box17503_13_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1498_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5918497a3a943924384a1a3814381a2517251425121a03210))).map Grid.toRows)
private def box17503_13_gram1499_run0 : Option (Grid 11) := box17503_13_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1499_run0_eq : (box17503_13_gram1498_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5918497a3a943924384a1a3814381a2517251425121a03210)) = box17503_13_gram1499_run0 := by decide +kernel

private def box17503_13_gram1499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1499_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5918497a3a9439243))).map Grid.toRows)
private def box17503_13_gram1499_run8 : Option (Grid 11) := box17503_13_gram1499_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1499_run8_eq : (box17503_13_gram1499_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298927682a5918497a3a9439243)) = box17503_13_gram1499_run8 := by decide +kernel

private def box17503_13_gram1499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1499_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_13_gram1499_run16 : Option (Grid 11) := box17503_13_gram1499_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1499_run16_eq : (box17503_13_gram1499_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_13_gram1499_run16 := by decide +kernel

private theorem box17503_13_gram1499_run : box17503_13_gram1498_left.bind (run row17503Orientation.signs 19 0x321032a921a993a8a298927682a5918497a3a943924384a1a3814381a2517251425121a03210) = box17503_13_gram1499_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8a298927682a5918497a3a943924384a1a3814381a2517251425121a03210 box17503_13_gram1499_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8a298927682a5918497a3a9439243 box17503_13_gram1499_run8_eq (box17503_13_gram1499_run16_eq))

def box17503_13_gram1499 : Tree 11 := .close 19 0x321032a921a993a8a298927682a5918497a3a943924384a1a3814381a2517251425121a03210
private theorem box17503_13_gram1499_checked : box17503_13_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1498_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1499_run (by decide +kernel)

private def box17503_13_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1498_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a995a893a891a851a850a8a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram1500_run0 : Option (Grid 11) := box17503_13_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1500_run0_eq : (box17503_13_gram1498_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a995a893a891a851a850a8a94384a140a1a3814381a0818031)) = box17503_13_gram1500_run0 := by decide +kernel

private def box17503_13_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1500_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a995a893a891a851a8))).map Grid.toRows)
private def box17503_13_gram1500_run8 : Option (Grid 11) := box17503_13_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1500_run8_eq : (box17503_13_gram1500_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a995a893a891a851a8)) = box17503_13_gram1500_run8 := by decide +kernel

private def box17503_13_gram1500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1500_run8.bind (run row17503Orientation.signs 5 0x80944093905292a1a251))).map Grid.toRows)
private def box17503_13_gram1500_run16 : Option (Grid 11) := box17503_13_gram1500_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1500_run16_eq : (box17503_13_gram1500_run8.bind (run row17503Orientation.signs 5 0x80944093905292a1a251)) = box17503_13_gram1500_run16 := by decide +kernel

private theorem box17503_13_gram1500_run : box17503_13_gram1498_right.bind (run row17503Orientation.signs 21 0x80944093905292a1a25150212130321032a995a893a891a851a850a8a94384a140a1a3814381a0818031) = box17503_13_gram1500_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80944093905292a1a25150212130321032a995a893a891a851a850a8a94384a140a1a3814381a0818031 box17503_13_gram1500_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80944093905292a1a25150212130321032a995a893a891a851a8 box17503_13_gram1500_run8_eq (box17503_13_gram1500_run16_eq))

def box17503_13_gram1500 : Tree 11 := .close 21 0x80944093905292a1a25150212130321032a995a893a891a851a850a8a94384a140a1a3814381a0818031
private theorem box17503_13_gram1500_checked : box17503_13_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1498_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1500_run (by decide +kernel)

def box17503_13_gram1498 : Tree 11 := .split 23 0x93a88295a94392a1a25121a095a893a8a94393a875a154a14381a251a94121a091a851a884a1a381a081a25121a0 1 8 (194224764434094) box17503_13_gram1499 box17503_13_gram1500
private theorem box17503_13_gram1498_checked : box17503_13_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1497_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1498_run box17503_13_gram1498_left_eq box17503_13_gram1498_right_eq box17503_13_gram1499_checked box17503_13_gram1500_checked

private def box17503_13_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1497_right.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a851a887a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1501_run0 : Option (Grid 11) := box17503_13_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run0_eq : (box17503_13_gram1497_right.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a851a887a3a94384a1a381a081a25121a0)) = box17503_13_gram1501_run0 := by decide +kernel

private def box17503_13_gram1501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1501_run0.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a8))).map Grid.toRows)
private def box17503_13_gram1501_run8 : Option (Grid 11) := box17503_13_gram1501_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run8_eq : (box17503_13_gram1501_run0.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a8)) = box17503_13_gram1501_run8 := by decide +kernel

private def box17503_13_gram1501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1501_run8.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a9439543))).map Grid.toRows)
private def box17503_13_gram1501_run16 : Option (Grid 11) := box17503_13_gram1501_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run16_eq : (box17503_13_gram1501_run8.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a9439543)) = box17503_13_gram1501_run16 := by decide +kernel

private def box17503_13_gram1501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1501_run16.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276))).map Grid.toRows)
private def box17503_13_gram1501_run24 : Option (Grid 11) := box17503_13_gram1501_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run24_eq : (box17503_13_gram1501_run16.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276)) = box17503_13_gram1501_run24 := by decide +kernel

private def box17503_13_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1501_run24.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a58295))).map Grid.toRows)
private def box17503_13_gram1501_run32 : Option (Grid 11) := box17503_13_gram1501_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run32_eq : (box17503_13_gram1501_run24.bind (run row17503Orientation.signs 8 0x32103254215442939243321093a84298927682a58295)) = box17503_13_gram1501_run32 := by decide +kernel

private def box17503_13_gram1501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1501_run32.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_13_gram1501_run40 : Option (Grid 11) := box17503_13_gram1501_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1501_run40_eq : (box17503_13_gram1501_run32.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_13_gram1501_run40 := by decide +kernel

private theorem box17503_13_gram1501_run : box17503_13_gram1497_right.bind (run row17503Orientation.signs 43 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a851a887a3a94384a1a381a081a25121a0) = box17503_13_gram1501_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a851a887a3a94384a1a381a081a25121a0 box17503_13_gram1501_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a8 box17503_13_gram1501_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a9439543 box17503_13_gram1501_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276 box17503_13_gram1501_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x32103254215442939243321093a84298927682a58295 box17503_13_gram1501_run32_eq (box17503_13_gram1501_run40_eq)))))

def box17503_13_gram1501 : Tree 11 := .close 43 0x32103254215442939243321093a84298927682a5829592437251425121a0321097a895a89276a943a251725121a097a893a8a943954387a175a154a14381a25121a093a853a851a887a3a94384a1a381a081a25121a0
private theorem box17503_13_gram1501_checked : box17503_13_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1497_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1501_run (by decide +kernel)

def box17503_13_gram1497 : Tree 11 := .split 4 0xa25151a8a081a031 8 10 (-70268880283622) box17503_13_gram1498 box17503_13_gram1501
private theorem box17503_13_gram1497_checked : box17503_13_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1496_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1497_run box17503_13_gram1497_left_eq box17503_13_gram1497_right_eq box17503_13_gram1498_checked box17503_13_gram1501_checked

private def box17503_13_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1496_right.bind (run row17503Orientation.signs 2 0x51a4a031))).map Grid.toRows)
private def box17503_13_gram1502_run0 : Option (Grid 11) := box17503_13_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1502_run0_eq : (box17503_13_gram1496_right.bind (run row17503Orientation.signs 2 0x51a4a031)) = box17503_13_gram1502_run0 := by decide +kernel

private theorem box17503_13_gram1502_run : box17503_13_gram1496_right.bind (run row17503Orientation.signs 2 0x51a4a031) = box17503_13_gram1502_run0 :=
  box17503_13_gram1502_run0_eq

private def box17503_13_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1502_run0 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1502_left : Option (Grid 11) := box17503_13_gram1502_leftRows.map Grid.ofRows
private theorem box17503_13_gram1502_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1502_run0 0 0 8 10 (-70268880283622) false = box17503_13_gram1502_left := by decide +kernel

private def box17503_13_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1502_run0 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1502_right : Option (Grid 11) := box17503_13_gram1502_rightRows.map Grid.ofRows
private theorem box17503_13_gram1502_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1502_run0 0 0 8 10 (-70268880283622) true = box17503_13_gram1502_right := by decide +kernel

private def box17503_13_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1502_left.bind (run row17503Orientation.signs 8 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941215053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1503_run0 : Option (Grid 11) := box17503_13_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1503_run0_eq : (box17503_13_gram1502_left.bind (run row17503Orientation.signs 8 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941215053a891a851a850a884a1a381a081)) = box17503_13_gram1503_run0 := by decide +kernel

private def box17503_13_gram1503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1503_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941))).map Grid.toRows)
private def box17503_13_gram1503_run8 : Option (Grid 11) := box17503_13_gram1503_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1503_run8_eq : (box17503_13_gram1503_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941)) = box17503_13_gram1503_run8 := by decide +kernel

private def box17503_13_gram1503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1503_run8.bind (run row17503Orientation.signs 7 0xa285829592a1a25121a095a893a8))).map Grid.toRows)
private def box17503_13_gram1503_run16 : Option (Grid 11) := box17503_13_gram1503_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1503_run16_eq : (box17503_13_gram1503_run8.bind (run row17503Orientation.signs 7 0xa285829592a1a25121a095a893a8)) = box17503_13_gram1503_run16 := by decide +kernel

private theorem box17503_13_gram1503_run : box17503_13_gram1502_left.bind (run row17503Orientation.signs 23 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941215053a891a851a850a884a1a381a081) = box17503_13_gram1503_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941215053a891a851a850a884a1a381a081 box17503_13_gram1503_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941 box17503_13_gram1503_run8_eq (box17503_13_gram1503_run16_eq))

private def box17503_13_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1503_run16 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1503_left : Option (Grid 11) := box17503_13_gram1503_leftRows.map Grid.ofRows
private theorem box17503_13_gram1503_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1503_run16 0 0 1 8 (194224764434094) false = box17503_13_gram1503_left := by decide +kernel

private def box17503_13_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1503_run16 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1503_right : Option (Grid 11) := box17503_13_gram1503_rightRows.map Grid.ofRows
private theorem box17503_13_gram1503_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1503_run16 0 0 1 8 (194224764434094) true = box17503_13_gram1503_right := by decide +kernel

private def box17503_13_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1503_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a851a850a89184a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_13_gram1504_run0 : Option (Grid 11) := box17503_13_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1504_run0_eq : (box17503_13_gram1503_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a851a850a89184a94384a140a1a3814381a0818031)) = box17503_13_gram1504_run0 := by decide +kernel

private def box17503_13_gram1504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1504_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a851a850a8))).map Grid.toRows)
private def box17503_13_gram1504_run8 : Option (Grid 11) := box17503_13_gram1504_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1504_run8_eq : (box17503_13_gram1504_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121a095a893a851a850a8)) = box17503_13_gram1504_run8 := by decide +kernel

private def box17503_13_gram1504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1504_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_13_gram1504_run16 : Option (Grid 11) := box17503_13_gram1504_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1504_run16_eq : (box17503_13_gram1504_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_13_gram1504_run16 := by decide +kernel

private theorem box17503_13_gram1504_run : box17503_13_gram1503_left.bind (run row17503Orientation.signs 19 0x80944093905292a1a251502121a095a893a851a850a89184a94384a140a1a3814381a0818031) = box17503_13_gram1504_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x80944093905292a1a251502121a095a893a851a850a89184a94384a140a1a3814381a0818031 box17503_13_gram1504_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a1a251502121a095a893a851a850a8 box17503_13_gram1504_run8_eq (box17503_13_gram1504_run16_eq))

def box17503_13_gram1504 : Tree 11 := .close 19 0x80944093905292a1a251502121a095a893a851a850a89184a94384a140a1a3814381a0818031
private theorem box17503_13_gram1504_checked : box17503_13_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1503_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1504_run (by decide +kernel)

private def box17503_13_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1503_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081a251803121a0))).map Grid.toRows)
private def box17503_13_gram1505_run0 : Option (Grid 11) := box17503_13_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1505_run0_eq : (box17503_13_gram1503_right.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081a251803121a0)) = box17503_13_gram1505_run0 := by decide +kernel

private def box17503_13_gram1505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1505_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a2514251325121a0321093a853a8))).map Grid.toRows)
private def box17503_13_gram1505_run8 : Option (Grid 11) := box17503_13_gram1505_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1505_run8_eq : (box17503_13_gram1505_run0.bind (run row17503Orientation.signs 8 0x321032542154429354a192a14351a2514251325121a0321093a853a8)) = box17503_13_gram1505_run8 := by decide +kernel

private def box17503_13_gram1505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1505_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1))).map Grid.toRows)
private def box17503_13_gram1505_run16 : Option (Grid 11) := box17503_13_gram1505_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1505_run16_eq : (box17503_13_gram1505_run8.bind (run row17503Orientation.signs 6 0x321032542154429354a192a1)) = box17503_13_gram1505_run16 := by decide +kernel

private theorem box17503_13_gram1505_run : box17503_13_gram1503_right.bind (run row17503Orientation.signs 22 0x321032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081a251803121a0) = box17503_13_gram1505_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081a251803121a0 box17503_13_gram1505_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429354a192a14351a2514251325121a0321093a853a8 box17503_13_gram1505_run8_eq (box17503_13_gram1505_run16_eq))

def box17503_13_gram1505 : Tree 11 := .close 22 0x321032542154429354a192a14351a2514251325121a0321093a853a851a8a943a3814381a081a251803121a0
private theorem box17503_13_gram1505_checked : box17503_13_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1503_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1505_run (by decide +kernel)

def box17503_13_gram1503 : Tree 11 := .split 23 0xa285829592a1a25121a095a893a8a9434351a25121a093a854a1a251a941215053a891a851a850a884a1a381a081 1 8 (194224764434094) box17503_13_gram1504 box17503_13_gram1505
private theorem box17503_13_gram1503_checked : box17503_13_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1502_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1503_run box17503_13_gram1503_left_eq box17503_13_gram1503_right_eq box17503_13_gram1504_checked box17503_13_gram1505_checked

private def box17503_13_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1502_right.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381a251a94191a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1506_run0 : Option (Grid 11) := box17503_13_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1506_run0_eq : (box17503_13_gram1502_right.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381a251a94191a851a850a884a1a381a081)) = box17503_13_gram1506_run0 := by decide +kernel

private def box17503_13_gram1506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_run0.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381))).map Grid.toRows)
private def box17503_13_gram1506_run8 : Option (Grid 11) := box17503_13_gram1506_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1506_run8_eq : (box17503_13_gram1506_run0.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381)) = box17503_13_gram1506_run8 := by decide +kernel

private def box17503_13_gram1506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_run8.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a8))).map Grid.toRows)
private def box17503_13_gram1506_run16 : Option (Grid 11) := box17503_13_gram1506_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1506_run16_eq : (box17503_13_gram1506_run8.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a8)) = box17503_13_gram1506_run16 := by decide +kernel

private def box17503_13_gram1506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_run16.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a0))).map Grid.toRows)
private def box17503_13_gram1506_run24 : Option (Grid 11) := box17503_13_gram1506_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1506_run24_eq : (box17503_13_gram1506_run16.bind (run row17503Orientation.signs 8 0xa25121a0a2859285a25121a08295a285a25121a0)) = box17503_13_gram1506_run24 := by decide +kernel

private def box17503_13_gram1506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_run24.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_13_gram1506_run32 : Option (Grid 11) := box17503_13_gram1506_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1506_run32_eq : (box17503_13_gram1506_run24.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_13_gram1506_run32 := by decide +kernel

private theorem box17503_13_gram1506_run : box17503_13_gram1502_right.bind (run row17503Orientation.signs 34 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381a251a94191a851a850a884a1a381a081) = box17503_13_gram1506_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381a251a94191a851a850a884a1a381a081 box17503_13_gram1506_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381 box17503_13_gram1506_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a8 box17503_13_gram1506_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a2859285a25121a08295a285a25121a0 box17503_13_gram1506_run24_eq (box17503_13_gram1506_run32_eq))))

private def box17503_13_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1506_run32 0 0 1 8 (194224764434094) false).map Grid.toRows)
private def box17503_13_gram1506_left : Option (Grid 11) := box17503_13_gram1506_leftRows.map Grid.ofRows
private theorem box17503_13_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1506_run32 0 0 1 8 (194224764434094) false = box17503_13_gram1506_left := by decide +kernel

private def box17503_13_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1506_run32 0 0 1 8 (194224764434094) true).map Grid.toRows)
private def box17503_13_gram1506_right : Option (Grid 11) := box17503_13_gram1506_rightRows.map Grid.ofRows
private theorem box17503_13_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1506_run32 0 0 1 8 (194224764434094) true = box17503_13_gram1506_right := by decide +kernel

private def box17503_13_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_left.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1a3814381a081a25172518031502121a0))).map Grid.toRows)
private def box17503_13_gram1507_run0 : Option (Grid 11) := box17503_13_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1507_run0_eq : (box17503_13_gram1506_left.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1a3814381a081a25172518031502121a0)) = box17503_13_gram1507_run0 := by decide +kernel

private def box17503_13_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1507_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1))).map Grid.toRows)
private def box17503_13_gram1507_run8 : Option (Grid 11) := box17503_13_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1507_run8_eq : (box17503_13_gram1507_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1)) = box17503_13_gram1507_run8 := by decide +kernel

private def box17503_13_gram1507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1507_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a8))).map Grid.toRows)
private def box17503_13_gram1507_run16 : Option (Grid 11) := box17503_13_gram1507_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1507_run16_eq : (box17503_13_gram1507_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502191802130321032a993a851a8)) = box17503_13_gram1507_run16 := by decide +kernel

private def box17503_13_gram1507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1507_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_13_gram1507_run24 : Option (Grid 11) := box17503_13_gram1507_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1507_run24_eq : (box17503_13_gram1507_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_13_gram1507_run24 := by decide +kernel

private theorem box17503_13_gram1507_run : box17503_13_gram1506_left.bind (run row17503Orientation.signs 26 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1a3814381a081a25172518031502121a0) = box17503_13_gram1507_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1a3814381a081a25172518031502121a0 box17503_13_gram1507_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1 box17503_13_gram1507_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a251502191802130321032a993a851a8 box17503_13_gram1507_run16_eq (box17503_13_gram1507_run24_eq)))

def box17503_13_gram1507 : Tree 11 := .close 26 0x905292a1a251502191802130321032a993a851a890a850a89276918497a3a943905284a1a3814381a081a25172518031502121a0
private theorem box17503_13_gram1507_checked : box17503_13_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1506_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1507_run (by decide +kernel)

private def box17503_13_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1506_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8a943905240a1a3814381a08142518031))).map Grid.toRows)
private def box17503_13_gram1508_run0 : Option (Grid 11) := box17503_13_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1508_run0_eq : (box17503_13_gram1506_right.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8a943905240a1a3814381a08142518031)) = box17503_13_gram1508_run0 := by decide +kernel

private def box17503_13_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1508_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8))).map Grid.toRows)
private def box17503_13_gram1508_run8 : Option (Grid 11) := box17503_13_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1508_run8_eq : (box17503_13_gram1508_run0.bind (run row17503Orientation.signs 8 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8)) = box17503_13_gram1508_run8 := by decide +kernel

private def box17503_13_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1508_run8.bind (run row17503Orientation.signs 7 0x20544293509254a192a142a15021))).map Grid.toRows)
private def box17503_13_gram1508_run16 : Option (Grid 11) := box17503_13_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1508_run16_eq : (box17503_13_gram1508_run8.bind (run row17503Orientation.signs 7 0x20544293509254a192a142a15021)) = box17503_13_gram1508_run16 := by decide +kernel

private theorem box17503_13_gram1508_run : box17503_13_gram1506_right.bind (run row17503Orientation.signs 23 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8a943905240a1a3814381a08142518031) = box17503_13_gram1508_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8a943905240a1a3814381a08142518031 box17503_13_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8 box17503_13_gram1508_run8_eq (box17503_13_gram1508_run16_eq))

def box17503_13_gram1508 : Tree 11 := .close 23 0x20544293509254a192a142a150212130321032a993a891a851a890a850a8a943905240a1a3814381a08142518031
private theorem box17503_13_gram1508_checked : box17503_13_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1506_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1508_run (by decide +kernel)

def box17503_13_gram1506 : Tree 11 := .split 34 0xa25121a0a2859285a25121a08295a285a25121a095a882a582959285a943a25121a095a893a882a5a943a25121a093a875a14381a251a94191a851a850a884a1a381a081 1 8 (194224764434094) box17503_13_gram1507 box17503_13_gram1508
private theorem box17503_13_gram1506_checked : box17503_13_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1502_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1506_run box17503_13_gram1506_left_eq box17503_13_gram1506_right_eq box17503_13_gram1507_checked box17503_13_gram1508_checked

def box17503_13_gram1502 : Tree 11 := .split 2 0x51a4a031 8 10 (-70268880283622) box17503_13_gram1503 box17503_13_gram1506
private theorem box17503_13_gram1502_checked : box17503_13_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1496_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1502_run box17503_13_gram1502_left_eq box17503_13_gram1502_right_eq box17503_13_gram1503_checked box17503_13_gram1506_checked

def box17503_13_gram1496 : Tree 11 := .split 10 0x954354a19381438153a891a851a884a1a3818031 1 10 (119780104881968) box17503_13_gram1497 box17503_13_gram1502
private theorem box17503_13_gram1496_checked : box17503_13_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1490_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1496_run box17503_13_gram1496_left_eq box17503_13_gram1496_right_eq box17503_13_gram1497_checked box17503_13_gram1502_checked

def box17503_13_gram1490 : Tree 11 := .split 3 0xa94191a891a4 1 8 (188213684013902) box17503_13_gram1491 box17503_13_gram1496
private theorem box17503_13_gram1490_checked : box17503_13_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1480_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1490_run box17503_13_gram1490_left_eq box17503_13_gram1490_right_eq box17503_13_gram1491_checked box17503_13_gram1496_checked

def box17503_13_gram1480 : Tree 11 := .split 0 0x0 1 10 (113591201807175) box17503_13_gram1481 box17503_13_gram1490
theorem box17503_13_gram1480_checked : box17503_13_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1479_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1480_run box17503_13_gram1480_left_eq box17503_13_gram1480_right_eq box17503_13_gram1481_checked box17503_13_gram1490_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
