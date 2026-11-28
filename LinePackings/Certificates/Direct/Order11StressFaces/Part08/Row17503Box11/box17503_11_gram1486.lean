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
private def box17503_11_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1485_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1486_run0 : Option (Grid 11) := box17503_11_gram1486_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1486_run0_eq : (box17503_11_gram1485_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1486_run0 := by decide +kernel

private theorem box17503_11_gram1486_run : box17503_11_gram1485_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1486_run0 :=
  box17503_11_gram1486_run0_eq

private def box17503_11_gram1486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1486_run0 0 0 8 10 (-24707699522149) false).map Grid.toRows)
private def box17503_11_gram1486_left : Option (Grid 11) := box17503_11_gram1486_leftRows.map Grid.ofRows
private theorem box17503_11_gram1486_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1486_run0 0 0 8 10 (-24707699522149) false = box17503_11_gram1486_left := by decide +kernel

private def box17503_11_gram1486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1486_run0 0 0 8 10 (-24707699522149) true).map Grid.toRows)
private def box17503_11_gram1486_right : Option (Grid 11) := box17503_11_gram1486_rightRows.map Grid.ofRows
private theorem box17503_11_gram1486_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1486_run0 0 0 8 10 (-24707699522149) true = box17503_11_gram1486_right := by decide +kernel

private def box17503_11_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1486_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_11_gram1487_run0 : Option (Grid 11) := box17503_11_gram1487_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1487_run0_eq : (box17503_11_gram1486_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_11_gram1487_run0 := by decide +kernel

private theorem box17503_11_gram1487_run : box17503_11_gram1486_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_11_gram1487_run0 :=
  box17503_11_gram1487_run0_eq

private def box17503_11_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1487_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram1487_left : Option (Grid 11) := box17503_11_gram1487_leftRows.map Grid.ofRows
private theorem box17503_11_gram1487_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1487_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1487_left := by decide +kernel

private def box17503_11_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1487_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram1487_right : Option (Grid 11) := box17503_11_gram1487_rightRows.map Grid.ofRows
private theorem box17503_11_gram1487_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1487_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1487_right := by decide +kernel

private def box17503_11_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1487_left.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_11_gram1488_run0 : Option (Grid 11) := box17503_11_gram1488_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1488_run0_eq : (box17503_11_gram1487_left.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_11_gram1488_run0 := by decide +kernel

private theorem box17503_11_gram1488_run : box17503_11_gram1487_left.bind (run row17503Orientation.signs 1 0x53a8) = box17503_11_gram1488_run0 :=
  box17503_11_gram1488_run0_eq

private def box17503_11_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1488_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1488_left : Option (Grid 11) := box17503_11_gram1488_leftRows.map Grid.ofRows
private theorem box17503_11_gram1488_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1488_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1488_left := by decide +kernel

private def box17503_11_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1488_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1488_right : Option (Grid 11) := box17503_11_gram1488_rightRows.map Grid.ofRows
private theorem box17503_11_gram1488_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1488_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1488_right := by decide +kernel

private def box17503_11_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1488_left.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a487a3518340a1a981a381a08187318031))).map Grid.toRows)
private def box17503_11_gram1489_run0 : Option (Grid 11) := box17503_11_gram1489_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run0_eq : (box17503_11_gram1488_left.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a487a3518340a1a981a381a08187318031)) = box17503_11_gram1489_run0 := by decide +kernel

private def box17503_11_gram1489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run0.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a4))).map Grid.toRows)
private def box17503_11_gram1489_run8 : Option (Grid 11) := box17503_11_gram1489_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run8_eq : (box17503_11_gram1489_run0.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a4)) = box17503_11_gram1489_run8 := by decide +kernel

private def box17503_11_gram1489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run8.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4))).map Grid.toRows)
private def box17503_11_gram1489_run16 : Option (Grid 11) := box17503_11_gram1489_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run16_eq : (box17503_11_gram1489_run8.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4)) = box17503_11_gram1489_run16 := by decide +kernel

private def box17503_11_gram1489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run16.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1))).map Grid.toRows)
private def box17503_11_gram1489_run24 : Option (Grid 11) := box17503_11_gram1489_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run24_eq : (box17503_11_gram1489_run16.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1)) = box17503_11_gram1489_run24 := by decide +kernel

private def box17503_11_gram1489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run24.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1489_run32 : Option (Grid 11) := box17503_11_gram1489_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run32_eq : (box17503_11_gram1489_run24.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0)) = box17503_11_gram1489_run32 := by decide +kernel

private def box17503_11_gram1489_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run32.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a285))).map Grid.toRows)
private def box17503_11_gram1489_run40 : Option (Grid 11) := box17503_11_gram1489_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run40_eq : (box17503_11_gram1489_run32.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a285)) = box17503_11_gram1489_run40 := by decide +kernel

private def box17503_11_gram1489_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run40.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a285))).map Grid.toRows)
private def box17503_11_gram1489_run48 : Option (Grid 11) := box17503_11_gram1489_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run48_eq : (box17503_11_gram1489_run40.bind (run row17503Orientation.signs 8 0x91a42193906260329231a980321021a8a285)) = box17503_11_gram1489_run48 := by decide +kernel

private def box17503_11_gram1489_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_run48.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_11_gram1489_run56 : Option (Grid 11) := box17503_11_gram1489_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1489_run56_eq : (box17503_11_gram1489_run48.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_11_gram1489_run56 := by decide +kernel

private theorem box17503_11_gram1489_run : box17503_11_gram1488_left.bind (run row17503Orientation.signs 57 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a487a3518340a1a981a381a08187318031) = box17503_11_gram1489_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a487a3518340a1a981a381a08187318031 box17503_11_gram1489_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a4 box17503_11_gram1489_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4 box17503_11_gram1489_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1 box17503_11_gram1489_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0 box17503_11_gram1489_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a285 box17503_11_gram1489_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x91a42193906260329231a980321021a8a285 box17503_11_gram1489_run48_eq (box17503_11_gram1489_run56_eq)))))))

private def box17503_11_gram1489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1489_run56 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1489_left : Option (Grid 11) := box17503_11_gram1489_leftRows.map Grid.ofRows
private theorem box17503_11_gram1489_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1489_run56 0 0 1 10 (112041907122222) false = box17503_11_gram1489_left := by decide +kernel

private def box17503_11_gram1489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1489_run56 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1489_right : Option (Grid 11) := box17503_11_gram1489_rightRows.map Grid.ofRows
private theorem box17503_11_gram1489_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1489_run56 0 0 1 10 (112041907122222) true = box17503_11_gram1489_right := by decide +kernel

private def box17503_11_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_11_gram1490_run0 : Option (Grid 11) := box17503_11_gram1490_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1490_run0_eq : (box17503_11_gram1489_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_11_gram1490_run0 := by decide +kernel

private theorem box17503_11_gram1490_run : box17503_11_gram1489_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_11_gram1490_run0 :=
  box17503_11_gram1490_run0_eq

def box17503_11_gram1490 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_11_gram1490_checked : box17503_11_gram1490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1489_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1490_run (by decide +kernel)

private def box17503_11_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1489_right.bind (run row17503Orientation.signs 8 0x9076609590a4607365926392509297629062603297a195a172a140a193819081a941a0419231a9809580918021303210))).map Grid.toRows)
private def box17503_11_gram1491_run0 : Option (Grid 11) := box17503_11_gram1491_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1491_run0_eq : (box17503_11_gram1489_right.bind (run row17503Orientation.signs 8 0x9076609590a4607365926392509297629062603297a195a172a140a193819081a941a0419231a9809580918021303210)) = box17503_11_gram1491_run0 := by decide +kernel

private def box17503_11_gram1491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1491_run0.bind (run row17503Orientation.signs 8 0x9076609590a4607365926392509297629062603297a195a172a140a193819081))).map Grid.toRows)
private def box17503_11_gram1491_run8 : Option (Grid 11) := box17503_11_gram1491_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1491_run8_eq : (box17503_11_gram1491_run0.bind (run row17503Orientation.signs 8 0x9076609590a4607365926392509297629062603297a195a172a140a193819081)) = box17503_11_gram1491_run8 := by decide +kernel

private def box17503_11_gram1491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1491_run8.bind (run row17503Orientation.signs 8 0x9076609590a460736592639250929762))).map Grid.toRows)
private def box17503_11_gram1491_run16 : Option (Grid 11) := box17503_11_gram1491_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1491_run16_eq : (box17503_11_gram1491_run8.bind (run row17503Orientation.signs 8 0x9076609590a460736592639250929762)) = box17503_11_gram1491_run16 := by decide +kernel

private theorem box17503_11_gram1491_run : box17503_11_gram1489_right.bind (run row17503Orientation.signs 24 0x9076609590a4607365926392509297629062603297a195a172a140a193819081a941a0419231a9809580918021303210) = box17503_11_gram1491_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9076609590a4607365926392509297629062603297a195a172a140a193819081a941a0419231a9809580918021303210 box17503_11_gram1491_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9076609590a4607365926392509297629062603297a195a172a140a193819081 box17503_11_gram1491_run8_eq (box17503_11_gram1491_run16_eq))

def box17503_11_gram1491 : Tree 11 := .close 24 0x9076609590a4607365926392509297629062603297a195a172a140a193819081a941a0419231a9809580918021303210
private theorem box17503_11_gram1491_checked : box17503_11_gram1491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1489_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1491_run (by decide +kernel)

def box17503_11_gram1489 : Tree 11 := .split 57 0x91a42193906260329231a980321021a8a28590626032923182a02130321021a8a28582a02130321021a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a1a2512130321093812130321051a891a4a9819081904121a0518070a850a891a487a3518340a1a981a381a08187318031 1 10 (112041907122222) box17503_11_gram1490 box17503_11_gram1491
private theorem box17503_11_gram1489_checked : box17503_11_gram1489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1488_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1489_run box17503_11_gram1489_left_eq box17503_11_gram1489_right_eq box17503_11_gram1490_checked box17503_11_gram1491_checked

private def box17503_11_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1488_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram1492_run0 : Option (Grid 11) := box17503_11_gram1492_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1492_run0_eq : (box17503_11_gram1488_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram1492_run0 := by decide +kernel

private theorem box17503_11_gram1492_run : box17503_11_gram1488_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram1492_run0 :=
  box17503_11_gram1492_run0_eq

private def box17503_11_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1492_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1492_left : Option (Grid 11) := box17503_11_gram1492_leftRows.map Grid.ofRows
private theorem box17503_11_gram1492_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1492_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1492_left := by decide +kernel

private def box17503_11_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1492_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1492_right : Option (Grid 11) := box17503_11_gram1492_rightRows.map Grid.ofRows
private theorem box17503_11_gram1492_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1492_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1492_right := by decide +kernel

private def box17503_11_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1492_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_11_gram1493_run0 : Option (Grid 11) := box17503_11_gram1493_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1493_run0_eq : (box17503_11_gram1492_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_11_gram1493_run0 := by decide +kernel

private theorem box17503_11_gram1493_run : box17503_11_gram1492_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_11_gram1493_run0 :=
  box17503_11_gram1493_run0_eq

def box17503_11_gram1493 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_11_gram1493_checked : box17503_11_gram1493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1492_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1493_run (by decide +kernel)

private def box17503_11_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1492_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a89184518384a053a887a340a1a381a041))).map Grid.toRows)
private def box17503_11_gram1494_run0 : Option (Grid 11) := box17503_11_gram1494_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1494_run0_eq : (box17503_11_gram1492_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a89184518384a053a887a340a1a381a041)) = box17503_11_gram1494_run0 := by decide +kernel

private def box17503_11_gram1494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1494_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a8))).map Grid.toRows)
private def box17503_11_gram1494_run8 : Option (Grid 11) := box17503_11_gram1494_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1494_run8_eq : (box17503_11_gram1494_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a8)) = box17503_11_gram1494_run8 := by decide +kernel

private def box17503_11_gram1494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1494_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1494_run16 : Option (Grid 11) := box17503_11_gram1494_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1494_run16_eq : (box17503_11_gram1494_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_11_gram1494_run16 := by decide +kernel

private def box17503_11_gram1494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1494_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1494_run24 : Option (Grid 11) := box17503_11_gram1494_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1494_run24_eq : (box17503_11_gram1494_run16.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_11_gram1494_run24 := by decide +kernel

private theorem box17503_11_gram1494_run : box17503_11_gram1492_right.bind (run row17503Orientation.signs 30 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a89184518384a053a887a340a1a381a041) = box17503_11_gram1494_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a89184518384a053a887a340a1a381a041 box17503_11_gram1494_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a8 box17503_11_gram1494_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_11_gram1494_run16_eq (box17503_11_gram1494_run24_eq)))

private def box17503_11_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1494_run24 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1494_left : Option (Grid 11) := box17503_11_gram1494_leftRows.map Grid.ofRows
private theorem box17503_11_gram1494_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1494_run24 0 0 8 10 (-37184014893588) false = box17503_11_gram1494_left := by decide +kernel

private def box17503_11_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1494_run24 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1494_right : Option (Grid 11) := box17503_11_gram1494_rightRows.map Grid.ofRows
private theorem box17503_11_gram1494_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1494_run24 0 0 8 10 (-37184014893588) true = box17503_11_gram1494_right := by decide +kernel

private def box17503_11_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1494_left.bind (run row17503Orientation.signs 8 0x9276728592a1a981978121a075a8a087a28587a1))).map Grid.toRows)
private def box17503_11_gram1495_run0 : Option (Grid 11) := box17503_11_gram1495_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1495_run0_eq : (box17503_11_gram1494_left.bind (run row17503Orientation.signs 8 0x9276728592a1a981978121a075a8a087a28587a1)) = box17503_11_gram1495_run0 := by decide +kernel

private def box17503_11_gram1495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1495_run0.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_11_gram1495_run8 : Option (Grid 11) := box17503_11_gram1495_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1495_run8_eq : (box17503_11_gram1495_run0.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_11_gram1495_run8 := by decide +kernel

private theorem box17503_11_gram1495_run : box17503_11_gram1494_left.bind (run row17503Orientation.signs 10 0x9276728592a1a981978121a075a8a087a28587a1) = box17503_11_gram1495_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9276728592a1a981978121a075a8a087a28587a1 box17503_11_gram1495_run0_eq (box17503_11_gram1495_run8_eq)

def box17503_11_gram1495 : Tree 11 := .close 10 0x9276728592a1a981978121a075a8a087a28587a1
private theorem box17503_11_gram1495_checked : box17503_11_gram1495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1494_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1495_run (by decide +kernel)

private def box17503_11_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1494_right.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285918487a340a1a981a381a08184a082a0))).map Grid.toRows)
private def box17503_11_gram1496_run0 : Option (Grid 11) := box17503_11_gram1496_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1496_run0_eq : (box17503_11_gram1494_right.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285918487a340a1a981a381a08184a082a0)) = box17503_11_gram1496_run0 := by decide +kernel

private def box17503_11_gram1496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1496_run0.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285))).map Grid.toRows)
private def box17503_11_gram1496_run8 : Option (Grid 11) := box17503_11_gram1496_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1496_run8_eq : (box17503_11_gram1496_run0.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285)) = box17503_11_gram1496_run8 := by decide +kernel

private def box17503_11_gram1496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1496_run8.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a0))).map Grid.toRows)
private def box17503_11_gram1496_run16 : Option (Grid 11) := box17503_11_gram1496_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1496_run16_eq : (box17503_11_gram1496_run8.bind (run row17503Orientation.signs 8 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a0)) = box17503_11_gram1496_run16 := by decide +kernel

private def box17503_11_gram1496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1496_run16.bind (run row17503Orientation.signs 7 0x542050a84298a0879276728597a4))).map Grid.toRows)
private def box17503_11_gram1496_run24 : Option (Grid 11) := box17503_11_gram1496_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1496_run24_eq : (box17503_11_gram1496_run16.bind (run row17503Orientation.signs 7 0x542050a84298a0879276728597a4)) = box17503_11_gram1496_run24 := by decide +kernel

private theorem box17503_11_gram1496_run : box17503_11_gram1494_right.bind (run row17503Orientation.signs 31 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285918487a340a1a981a381a08184a082a0) = box17503_11_gram1496_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285918487a340a1a981a381a08184a082a0 box17503_11_gram1496_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285 box17503_11_gram1496_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a0 box17503_11_gram1496_run16_eq (box17503_11_gram1496_run24_eq)))

def box17503_11_gram1496 : Tree 11 := .close 31 0x542050a84298a0879276728597a4708387a175a174a154a17451923182a042a0213075a832a871a851a821a8a285918487a340a1a981a381a08184a082a0
private theorem box17503_11_gram1496_checked : box17503_11_gram1496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1494_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1496_run (by decide +kernel)

def box17503_11_gram1494 : Tree 11 := .split 30 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a054a19381a25151a89184518384a053a887a340a1a381a041 8 10 (-37184014893588) box17503_11_gram1495 box17503_11_gram1496
private theorem box17503_11_gram1494_checked : box17503_11_gram1494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1492_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1494_run box17503_11_gram1494_left_eq box17503_11_gram1494_right_eq box17503_11_gram1495_checked box17503_11_gram1496_checked

def box17503_11_gram1492 : Tree 11 := .split 2 0xa0818031 1 10 (112041907122222) box17503_11_gram1493 box17503_11_gram1494
private theorem box17503_11_gram1492_checked : box17503_11_gram1492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1488_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1492_run box17503_11_gram1492_left_eq box17503_11_gram1492_right_eq box17503_11_gram1493_checked box17503_11_gram1494_checked

def box17503_11_gram1488 : Tree 11 := .split 1 0x53a8 1 8 (126722505192529) box17503_11_gram1489 box17503_11_gram1492
private theorem box17503_11_gram1488_checked : box17503_11_gram1488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1487_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1488_run box17503_11_gram1488_left_eq box17503_11_gram1488_right_eq box17503_11_gram1489_checked box17503_11_gram1492_checked

private def box17503_11_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1487_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_11_gram1497_run0 : Option (Grid 11) := box17503_11_gram1497_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1497_run0_eq : (box17503_11_gram1487_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_11_gram1497_run0 := by decide +kernel

private theorem box17503_11_gram1497_run : box17503_11_gram1487_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_11_gram1497_run0 :=
  box17503_11_gram1497_run0_eq

private def box17503_11_gram1497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1497_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1497_left : Option (Grid 11) := box17503_11_gram1497_leftRows.map Grid.ofRows
private theorem box17503_11_gram1497_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1497_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1497_left := by decide +kernel

private def box17503_11_gram1497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1497_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1497_right : Option (Grid 11) := box17503_11_gram1497_rightRows.map Grid.ofRows
private theorem box17503_11_gram1497_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1497_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1497_right := by decide +kernel

private def box17503_11_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1497_left.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a0518050a840a1a0818031))).map Grid.toRows)
private def box17503_11_gram1498_run0 : Option (Grid 11) := box17503_11_gram1498_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1498_run0_eq : (box17503_11_gram1497_left.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a0518050a840a1a0818031)) = box17503_11_gram1498_run0 := by decide +kernel

private def box17503_11_gram1498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_run0.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_11_gram1498_run8 : Option (Grid 11) := box17503_11_gram1498_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1498_run8_eq : (box17503_11_gram1498_run0.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381)) = box17503_11_gram1498_run8 := by decide +kernel

private def box17503_11_gram1498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_run8.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_11_gram1498_run16 : Option (Grid 11) := box17503_11_gram1498_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1498_run16_eq : (box17503_11_gram1498_run8.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381)) = box17503_11_gram1498_run16 := by decide +kernel

private def box17503_11_gram1498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_run16.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_11_gram1498_run24 : Option (Grid 11) := box17503_11_gram1498_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1498_run24_eq : (box17503_11_gram1498_run16.bind (run row17503Orientation.signs 8 0x91844381403184a043104381403184a043104381403184a043104381)) = box17503_11_gram1498_run24 := by decide +kernel

private def box17503_11_gram1498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_run24.bind (run row17503Orientation.signs 6 0x91844381403184a043104381))).map Grid.toRows)
private def box17503_11_gram1498_run32 : Option (Grid 11) := box17503_11_gram1498_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1498_run32_eq : (box17503_11_gram1498_run24.bind (run row17503Orientation.signs 6 0x91844381403184a043104381)) = box17503_11_gram1498_run32 := by decide +kernel

private theorem box17503_11_gram1498_run : box17503_11_gram1497_left.bind (run row17503Orientation.signs 38 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a0518050a840a1a0818031) = box17503_11_gram1498_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a0518050a840a1a0818031 box17503_11_gram1498_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381 box17503_11_gram1498_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381 box17503_11_gram1498_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x91844381403184a043104381403184a043104381403184a043104381 box17503_11_gram1498_run24_eq (box17503_11_gram1498_run32_eq))))

private def box17503_11_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1498_run32 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1498_left : Option (Grid 11) := box17503_11_gram1498_leftRows.map Grid.ofRows
private theorem box17503_11_gram1498_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1498_run32 0 0 1 10 (136994537865100) false = box17503_11_gram1498_left := by decide +kernel

private def box17503_11_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1498_run32 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1498_right : Option (Grid 11) := box17503_11_gram1498_rightRows.map Grid.ofRows
private theorem box17503_11_gram1498_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1498_run32 0 0 1 10 (136994537865100) true = box17503_11_gram1498_right := by decide +kernel

private def box17503_11_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_left.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a19381a25184a021a051a887a3a081a341))).map Grid.toRows)
private def box17503_11_gram1499_run0 : Option (Grid 11) := box17503_11_gram1499_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1499_run0_eq : (box17503_11_gram1498_left.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a19381a25184a021a051a887a3a081a341)) = box17503_11_gram1499_run0 := by decide +kernel

private def box17503_11_gram1499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1499_run0.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a1))).map Grid.toRows)
private def box17503_11_gram1499_run8 : Option (Grid 11) := box17503_11_gram1499_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1499_run8_eq : (box17503_11_gram1499_run0.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a1)) = box17503_11_gram1499_run8 := by decide +kernel

private def box17503_11_gram1499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1499_run8.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310))).map Grid.toRows)
private def box17503_11_gram1499_run16 : Option (Grid 11) := box17503_11_gram1499_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1499_run16_eq : (box17503_11_gram1499_run8.bind (run row17503Orientation.signs 8 0x907690846073639297629781938192318031703184a032a072302130a310)) = box17503_11_gram1499_run16 := by decide +kernel

private def box17503_11_gram1499_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1499_run16.bind (run row17503Orientation.signs 7 0x9076908460736392976297819381))).map Grid.toRows)
private def box17503_11_gram1499_run24 : Option (Grid 11) := box17503_11_gram1499_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1499_run24_eq : (box17503_11_gram1499_run16.bind (run row17503Orientation.signs 7 0x9076908460736392976297819381)) = box17503_11_gram1499_run24 := by decide +kernel

private theorem box17503_11_gram1499_run : box17503_11_gram1498_left.bind (run row17503Orientation.signs 31 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a19381a25184a021a051a887a3a081a341) = box17503_11_gram1499_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a19381a25184a021a051a887a3a081a341 box17503_11_gram1499_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a1 box17503_11_gram1499_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x907690846073639297629781938192318031703184a032a072302130a310 box17503_11_gram1499_run16_eq (box17503_11_gram1499_run24_eq)))

def box17503_11_gram1499 : Tree 11 := .close 31 0x907690846073639297629781938192318031703184a032a072302130a310321070a8a087918471837083817387a19381a25184a021a051a887a3a081a341
private theorem box17503_11_gram1499_checked : box17503_11_gram1499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1498_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1499_run (by decide +kernel)

private def box17503_11_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1498_right.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a8918490849381a341a041403184a021a04310))).map Grid.toRows)
private def box17503_11_gram1500_run0 : Option (Grid 11) := box17503_11_gram1500_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1500_run0_eq : (box17503_11_gram1498_right.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a8918490849381a341a041403184a021a04310)) = box17503_11_gram1500_run0 := by decide +kernel

private def box17503_11_gram1500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1500_run0.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a89184))).map Grid.toRows)
private def box17503_11_gram1500_run8 : Option (Grid 11) := box17503_11_gram1500_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1500_run8_eq : (box17503_11_gram1500_run0.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a89184)) = box17503_11_gram1500_run8 := by decide +kernel

private def box17503_11_gram1500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1500_run8.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a0))).map Grid.toRows)
private def box17503_11_gram1500_run16 : Option (Grid 11) := box17503_11_gram1500_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1500_run16_eq : (box17503_11_gram1500_run8.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a0)) = box17503_11_gram1500_run16 := by decide +kernel

private def box17503_11_gram1500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1500_run16.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052))).map Grid.toRows)
private def box17503_11_gram1500_run24 : Option (Grid 11) := box17503_11_gram1500_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1500_run24_eq : (box17503_11_gram1500_run16.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052)) = box17503_11_gram1500_run24 := by decide +kernel

private def box17503_11_gram1500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1500_run24.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290))).map Grid.toRows)
private def box17503_11_gram1500_run32 : Option (Grid 11) := box17503_11_gram1500_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1500_run32_eq : (box17503_11_gram1500_run24.bind (run row17503Orientation.signs 8 0x8094905295a19231403132a021a0a290)) = box17503_11_gram1500_run32 := by decide +kernel

private theorem box17503_11_gram1500_run : box17503_11_gram1498_right.bind (run row17503Orientation.signs 40 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a8918490849381a341a041403184a021a04310) = box17503_11_gram1500_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a8918490849381a341a041403184a021a04310 box17503_11_gram1500_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a89184 box17503_11_gram1500_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a0 box17503_11_gram1500_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052 box17503_11_gram1500_run24_eq (box17503_11_gram1500_run32_eq))))

def box17503_11_gram1500 : Tree 11 := .close 40 0x8094905295a19231403132a021a0a290a9809180a9402130a285918490849052a98143819231403184a082a032a021a09580a25021304310321051a850a8918490849381a341a041403184a021a04310
private theorem box17503_11_gram1500_checked : box17503_11_gram1500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1498_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1500_run (by decide +kernel)

def box17503_11_gram1498 : Tree 11 := .split 38 0x91844381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0431043814081904184a0518050a840a1a0818031 1 10 (136994537865100) box17503_11_gram1499 box17503_11_gram1500
private theorem box17503_11_gram1498_checked : box17503_11_gram1498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1497_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1498_run box17503_11_gram1498_left_eq box17503_11_gram1498_right_eq box17503_11_gram1499_checked box17503_11_gram1500_checked

private def box17503_11_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1497_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1501_run0 : Option (Grid 11) := box17503_11_gram1501_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1501_run0_eq : (box17503_11_gram1497_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031)) = box17503_11_gram1501_run0 := by decide +kernel

private theorem box17503_11_gram1501_run : box17503_11_gram1497_right.bind (run row17503Orientation.signs 6 0x90319381918484a1a0818031) = box17503_11_gram1501_run0 :=
  box17503_11_gram1501_run0_eq

private def box17503_11_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1501_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1501_left : Option (Grid 11) := box17503_11_gram1501_leftRows.map Grid.ofRows
private theorem box17503_11_gram1501_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1501_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1501_left := by decide +kernel

private def box17503_11_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1501_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1501_right : Option (Grid 11) := box17503_11_gram1501_rightRows.map Grid.ofRows
private theorem box17503_11_gram1501_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1501_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1501_right := by decide +kernel

private def box17503_11_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1501_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a840a1a081))).map Grid.toRows)
private def box17503_11_gram1502_run0 : Option (Grid 11) := box17503_11_gram1502_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1502_run0_eq : (box17503_11_gram1501_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a840a1a081)) = box17503_11_gram1502_run0 := by decide +kernel

private def box17503_11_gram1502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1502_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1502_run8 : Option (Grid 11) := box17503_11_gram1502_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1502_run8_eq : (box17503_11_gram1502_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_11_gram1502_run8 := by decide +kernel

private def box17503_11_gram1502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1502_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1502_run16 : Option (Grid 11) := box17503_11_gram1502_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1502_run16_eq : (box17503_11_gram1502_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1502_run16 := by decide +kernel

private theorem box17503_11_gram1502_run : box17503_11_gram1501_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a840a1a081) = box17503_11_gram1502_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a840a1a081 box17503_11_gram1502_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_11_gram1502_run8_eq (box17503_11_gram1502_run16_eq))

private def box17503_11_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1502_run16 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1502_left : Option (Grid 11) := box17503_11_gram1502_leftRows.map Grid.ofRows
private theorem box17503_11_gram1502_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1502_run16 0 0 8 10 (-37184014893588) false = box17503_11_gram1502_left := by decide +kernel

private def box17503_11_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1502_run16 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1502_right : Option (Grid 11) := box17503_11_gram1502_rightRows.map Grid.ofRows
private theorem box17503_11_gram1502_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1502_run16 0 0 8 10 (-37184014893588) true = box17503_11_gram1502_right := by decide +kernel

private def box17503_11_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1502_left.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981938182a0a28591849084438184a082a0))).map Grid.toRows)
private def box17503_11_gram1503_run0 : Option (Grid 11) := box17503_11_gram1503_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run0_eq : (box17503_11_gram1502_left.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981938182a0a28591849084438184a082a0)) = box17503_11_gram1503_run0 := by decide +kernel

private def box17503_11_gram1503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run0.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981))).map Grid.toRows)
private def box17503_11_gram1503_run8 : Option (Grid 11) := box17503_11_gram1503_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run8_eq : (box17503_11_gram1503_run0.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981)) = box17503_11_gram1503_run8 := by decide +kernel

private def box17503_11_gram1503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run8.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a1))).map Grid.toRows)
private def box17503_11_gram1503_run16 : Option (Grid 11) := box17503_11_gram1503_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run16_eq : (box17503_11_gram1503_run8.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a1)) = box17503_11_gram1503_run16 := by decide +kernel

private def box17503_11_gram1503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run16.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a98193819231))).map Grid.toRows)
private def box17503_11_gram1503_run24 : Option (Grid 11) := box17503_11_gram1503_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run24_eq : (box17503_11_gram1503_run16.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a98193819231)) = box17503_11_gram1503_run24 := by decide +kernel

private def box17503_11_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run24.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982))).map Grid.toRows)
private def box17503_11_gram1503_run32 : Option (Grid 11) := box17503_11_gram1503_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run32_eq : (box17503_11_gram1503_run24.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982)) = box17503_11_gram1503_run32 := by decide +kernel

private def box17503_11_gram1503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run32.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130))).map Grid.toRows)
private def box17503_11_gram1503_run40 : Option (Grid 11) := box17503_11_gram1503_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run40_eq : (box17503_11_gram1503_run32.bind (run row17503Orientation.signs 8 0x973297a192a1a97197617261a980a9402130)) = box17503_11_gram1503_run40 := by decide +kernel

private def box17503_11_gram1503_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1503_run40.bind (run row17503Orientation.signs 1 0x9732))).map Grid.toRows)
private def box17503_11_gram1503_run48 : Option (Grid 11) := box17503_11_gram1503_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1503_run48_eq : (box17503_11_gram1503_run40.bind (run row17503Orientation.signs 1 0x9732)) = box17503_11_gram1503_run48 := by decide +kernel

private theorem box17503_11_gram1503_run : box17503_11_gram1502_left.bind (run row17503Orientation.signs 49 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981938182a0a28591849084438184a082a0) = box17503_11_gram1503_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981938182a0a28591849084438184a082a0 box17503_11_gram1503_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981 box17503_11_gram1503_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a1 box17503_11_gram1503_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a98193819231 box17503_11_gram1503_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982 box17503_11_gram1503_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x973297a192a1a97197617261a980a9402130 box17503_11_gram1503_run40_eq (box17503_11_gram1503_run48_eq))))))

def box17503_11_gram1503 : Tree 11 := .close 49 0x973297a192a1a97197617261a980a9402130612032106198729691a421a44293a982976290628652603272a1a9819381923182a021a03210a28591a421a4a98292a182a042a021a072a84298a28592a1a981938182a0a28591849084438184a082a0
private theorem box17503_11_gram1503_checked : box17503_11_gram1503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1502_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1503_run (by decide +kernel)

private def box17503_11_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1502_right.bind (run row17503Orientation.signs 8 0x21a72197729692769781923121a072a832a8a087a2859184718387a1938184a082a0918487a3a381a08184a0))).map Grid.toRows)
private def box17503_11_gram1504_run0 : Option (Grid 11) := box17503_11_gram1504_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1504_run0_eq : (box17503_11_gram1502_right.bind (run row17503Orientation.signs 8 0x21a72197729692769781923121a072a832a8a087a2859184718387a1938184a082a0918487a3a381a08184a0)) = box17503_11_gram1504_run0 := by decide +kernel

private def box17503_11_gram1504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1504_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769781923121a072a832a8a087a2859184718387a1))).map Grid.toRows)
private def box17503_11_gram1504_run8 : Option (Grid 11) := box17503_11_gram1504_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1504_run8_eq : (box17503_11_gram1504_run0.bind (run row17503Orientation.signs 8 0x21a72197729692769781923121a072a832a8a087a2859184718387a1)) = box17503_11_gram1504_run8 := by decide +kernel

private def box17503_11_gram1504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1504_run8.bind (run row17503Orientation.signs 6 0x21a721977296927697819231))).map Grid.toRows)
private def box17503_11_gram1504_run16 : Option (Grid 11) := box17503_11_gram1504_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1504_run16_eq : (box17503_11_gram1504_run8.bind (run row17503Orientation.signs 6 0x21a721977296927697819231)) = box17503_11_gram1504_run16 := by decide +kernel

private theorem box17503_11_gram1504_run : box17503_11_gram1502_right.bind (run row17503Orientation.signs 22 0x21a72197729692769781923121a072a832a8a087a2859184718387a1938184a082a0918487a3a381a08184a0) = box17503_11_gram1504_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a72197729692769781923121a072a832a8a087a2859184718387a1938184a082a0918487a3a381a08184a0 box17503_11_gram1504_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a72197729692769781923121a072a832a8a087a2859184718387a1 box17503_11_gram1504_run8_eq (box17503_11_gram1504_run16_eq))

def box17503_11_gram1504 : Tree 11 := .close 22 0x21a72197729692769781923121a072a832a8a087a2859184718387a1938184a082a0918487a3a381a08184a0
private theorem box17503_11_gram1504_checked : box17503_11_gram1504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1502_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1504_run (by decide +kernel)

def box17503_11_gram1502 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a840a1a081 8 10 (-37184014893588) box17503_11_gram1503 box17503_11_gram1504
private theorem box17503_11_gram1502_checked : box17503_11_gram1502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1501_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1502_run box17503_11_gram1502_left_eq box17503_11_gram1502_right_eq box17503_11_gram1503_checked box17503_11_gram1504_checked

private def box17503_11_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1501_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a440a1a041))).map Grid.toRows)
private def box17503_11_gram1505_run0 : Option (Grid 11) := box17503_11_gram1505_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1505_run0_eq : (box17503_11_gram1501_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a440a1a041)) = box17503_11_gram1505_run0 := by decide +kernel

private def box17503_11_gram1505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1505_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1505_run8 : Option (Grid 11) := box17503_11_gram1505_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1505_run8_eq : (box17503_11_gram1505_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_11_gram1505_run8 := by decide +kernel

private def box17503_11_gram1505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1505_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1505_run16 : Option (Grid 11) := box17503_11_gram1505_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1505_run16_eq : (box17503_11_gram1505_run8.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_11_gram1505_run16 := by decide +kernel

private theorem box17503_11_gram1505_run : box17503_11_gram1501_right.bind (run row17503Orientation.signs 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a440a1a041) = box17503_11_gram1505_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a440a1a041 box17503_11_gram1505_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_11_gram1505_run8_eq (box17503_11_gram1505_run16_eq))

private def box17503_11_gram1505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1505_run16 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1505_left : Option (Grid 11) := box17503_11_gram1505_leftRows.map Grid.ofRows
private theorem box17503_11_gram1505_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1505_run16 0 0 8 10 (-37184014893588) false = box17503_11_gram1505_left := by decide +kernel

private def box17503_11_gram1505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1505_run16 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1505_right : Option (Grid 11) := box17503_11_gram1505_rightRows.map Grid.ofRows
private theorem box17503_11_gram1505_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1505_run16 0 0 8 10 (-37184014893588) true = box17503_11_gram1505_right := by decide +kernel

private def box17503_11_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1505_left.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a851a850a8a28591849084a381438184a0))).map Grid.toRows)
private def box17503_11_gram1506_run0 : Option (Grid 11) := box17503_11_gram1506_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run0_eq : (box17503_11_gram1505_left.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a851a850a8a28591849084a381438184a0)) = box17503_11_gram1506_run0 := by decide +kernel

private def box17503_11_gram1506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_run0.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a8))).map Grid.toRows)
private def box17503_11_gram1506_run8 : Option (Grid 11) := box17503_11_gram1506_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run8_eq : (box17503_11_gram1506_run0.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a8)) = box17503_11_gram1506_run8 := by decide +kernel

private def box17503_11_gram1506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_run8.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a0))).map Grid.toRows)
private def box17503_11_gram1506_run16 : Option (Grid 11) := box17503_11_gram1506_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run16_eq : (box17503_11_gram1506_run8.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a0)) = box17503_11_gram1506_run16 := by decide +kernel

private def box17503_11_gram1506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_run16.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a982))).map Grid.toRows)
private def box17503_11_gram1506_run24 : Option (Grid 11) := box17503_11_gram1506_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run24_eq : (box17503_11_gram1506_run16.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a982)) = box17503_11_gram1506_run24 := by decide +kernel

private def box17503_11_gram1506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_run24.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a982))).map Grid.toRows)
private def box17503_11_gram1506_run32 : Option (Grid 11) := box17503_11_gram1506_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run32_eq : (box17503_11_gram1506_run24.bind (run row17503Orientation.signs 8 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a982)) = box17503_11_gram1506_run32 := by decide +kernel

private def box17503_11_gram1506_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_run32.bind (run row17503Orientation.signs 7 0xa28591a4a982958292a1a9819081))).map Grid.toRows)
private def box17503_11_gram1506_run40 : Option (Grid 11) := box17503_11_gram1506_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1506_run40_eq : (box17503_11_gram1506_run32.bind (run row17503Orientation.signs 7 0xa28591a4a982958292a1a9819081)) = box17503_11_gram1506_run40 := by decide +kernel

private theorem box17503_11_gram1506_run : box17503_11_gram1505_left.bind (run row17503Orientation.signs 47 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a851a850a8a28591849084a381438184a0) = box17503_11_gram1506_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a851a850a8a28591849084a381438184a0 box17503_11_gram1506_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a8 box17503_11_gram1506_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a0 box17503_11_gram1506_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a982 box17503_11_gram1506_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a982 box17503_11_gram1506_run32_eq (box17503_11_gram1506_run40_eq)))))

private def box17503_11_gram1506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1506_run40 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1506_left : Option (Grid 11) := box17503_11_gram1506_leftRows.map Grid.ofRows
private theorem box17503_11_gram1506_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1506_run40 0 0 1 8 (138831440114157) false = box17503_11_gram1506_left := by decide +kernel

private def box17503_11_gram1506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1506_run40 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1506_right : Option (Grid 11) := box17503_11_gram1506_rightRows.map Grid.ofRows
private theorem box17503_11_gram1506_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1506_run40 0 0 1 8 (138831440114157) true = box17503_11_gram1506_right := by decide +kernel

private def box17503_11_gram1507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_left.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a0958050a8a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram1507_run0 : Option (Grid 11) := box17503_11_gram1507_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1507_run0_eq : (box17503_11_gram1506_left.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a0958050a8a3819381a08190818031)) = box17503_11_gram1507_run0 := by decide +kernel

private def box17503_11_gram1507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1507_run0.bind (run row17503Orientation.signs 6 0x809490524081923184a032a0))).map Grid.toRows)
private def box17503_11_gram1507_run8 : Option (Grid 11) := box17503_11_gram1507_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1507_run8_eq : (box17503_11_gram1507_run0.bind (run row17503Orientation.signs 6 0x809490524081923184a032a0)) = box17503_11_gram1507_run8 := by decide +kernel

private theorem box17503_11_gram1507_run : box17503_11_gram1506_left.bind (run row17503Orientation.signs 14 0x809490524081923184a032a021a0958050a8a3819381a08190818031) = box17503_11_gram1507_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490524081923184a032a021a0958050a8a3819381a08190818031 box17503_11_gram1507_run0_eq (box17503_11_gram1507_run8_eq)

def box17503_11_gram1507 : Tree 11 := .close 14 0x809490524081923184a032a021a0958050a8a3819381a08190818031
private theorem box17503_11_gram1507_checked : box17503_11_gram1507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1506_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1507_run (by decide +kernel)

private def box17503_11_gram1508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1506_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a98193814381a08190814081803121a09580))).map Grid.toRows)
private def box17503_11_gram1508_run0 : Option (Grid 11) := box17503_11_gram1508_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1508_run0_eq : (box17503_11_gram1506_right.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a98193814381a08190814081803121a09580)) = box17503_11_gram1508_run0 := by decide +kernel

private def box17503_11_gram1508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1508_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a981))).map Grid.toRows)
private def box17503_11_gram1508_run8 : Option (Grid 11) := box17503_11_gram1508_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1508_run8_eq : (box17503_11_gram1508_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a981)) = box17503_11_gram1508_run8 := by decide +kernel

private def box17503_11_gram1508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1508_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a8))).map Grid.toRows)
private def box17503_11_gram1508_run16 : Option (Grid 11) := box17503_11_gram1508_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1508_run16_eq : (box17503_11_gram1508_run8.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408184a021a0a92050a8)) = box17503_11_gram1508_run16 := by decide +kernel

private def box17503_11_gram1508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1508_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_11_gram1508_run24 : Option (Grid 11) := box17503_11_gram1508_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1508_run24_eq : (box17503_11_gram1508_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_11_gram1508_run24 := by decide +kernel

private theorem box17503_11_gram1508_run : box17503_11_gram1506_right.bind (run row17503Orientation.signs 26 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a98193814381a08190814081803121a09580) = box17503_11_gram1508_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a98193814381a08190814081803121a09580 box17503_11_gram1508_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a981 box17503_11_gram1508_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094905292a1a981408184a021a0a92050a8 box17503_11_gram1508_run16_eq (box17503_11_gram1508_run24_eq)))

def box17503_11_gram1508 : Tree 11 := .close 26 0x40988094905292a1a981408184a021a0a92050a891a495439243a9829582905292a1a98193814381a08190814081803121a09580
private theorem box17503_11_gram1508_checked : box17503_11_gram1508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1506_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1508_run (by decide +kernel)

def box17503_11_gram1506 : Tree 11 := .split 47 0xa28591a4a982958292a1a981908182a091a4a98292a1a981a28591a4a98292a1a98182a021a04298a28591a4a98282a0a28582a0a285924332a882a042a04298a285928554a1938182a0958053a851a850a8a28591849084a381438184a0 1 8 (138831440114157) box17503_11_gram1507 box17503_11_gram1508
private theorem box17503_11_gram1506_checked : box17503_11_gram1506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1505_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1506_run box17503_11_gram1506_left_eq box17503_11_gram1506_right_eq box17503_11_gram1507_checked box17503_11_gram1508_checked

private def box17503_11_gram1509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1505_right.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8a2859184908440a1a08184a082a042a0))).map Grid.toRows)
private def box17503_11_gram1509_run0 : Option (Grid 11) := box17503_11_gram1509_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run0_eq : (box17503_11_gram1505_right.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8a2859184908440a1a08184a082a042a0)) = box17503_11_gram1509_run0 := by decide +kernel

private def box17503_11_gram1509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8))).map Grid.toRows)
private def box17503_11_gram1509_run8 : Option (Grid 11) := box17503_11_gram1509_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run8_eq : (box17503_11_gram1509_run0.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8)) = box17503_11_gram1509_run8 := by decide +kernel

private def box17503_11_gram1509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a2859285))).map Grid.toRows)
private def box17503_11_gram1509_run16 : Option (Grid 11) := box17503_11_gram1509_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run16_eq : (box17503_11_gram1509_run8.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a2859285)) = box17503_11_gram1509_run16 := by decide +kernel

private def box17503_11_gram1509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381))).map Grid.toRows)
private def box17503_11_gram1509_run24 : Option (Grid 11) := box17503_11_gram1509_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run24_eq : (box17503_11_gram1509_run16.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381)) = box17503_11_gram1509_run24 := by decide +kernel

private def box17503_11_gram1509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run24.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a0))).map Grid.toRows)
private def box17503_11_gram1509_run32 : Option (Grid 11) := box17503_11_gram1509_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run32_eq : (box17503_11_gram1509_run24.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a0)) = box17503_11_gram1509_run32 := by decide +kernel

private def box17503_11_gram1509_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run32.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a0))).map Grid.toRows)
private def box17503_11_gram1509_run40 : Option (Grid 11) := box17503_11_gram1509_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run40_eq : (box17503_11_gram1509_run32.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a0)) = box17503_11_gram1509_run40 := by decide +kernel

private def box17503_11_gram1509_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run40.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a285))).map Grid.toRows)
private def box17503_11_gram1509_run48 : Option (Grid 11) := box17503_11_gram1509_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run48_eq : (box17503_11_gram1509_run40.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a285)) = box17503_11_gram1509_run48 := by decide +kernel

private def box17503_11_gram1509_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run48.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a920))).map Grid.toRows)
private def box17503_11_gram1509_run56 : Option (Grid 11) := box17503_11_gram1509_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run56_eq : (box17503_11_gram1509_run48.bind (run row17503Orientation.signs 8 0x93212130321091a421a4429393819231a92191a4a920)) = box17503_11_gram1509_run56 := by decide +kernel

private def box17503_11_gram1509_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1509_run56.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_11_gram1509_run64 : Option (Grid 11) := box17503_11_gram1509_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1509_run64_eq : (box17503_11_gram1509_run56.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_11_gram1509_run64 := by decide +kernel

private theorem box17503_11_gram1509_run : box17503_11_gram1505_right.bind (run row17503Orientation.signs 67 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8a2859184908440a1a08184a082a042a0) = box17503_11_gram1509_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8a2859184908440a1a08184a082a042a0 box17503_11_gram1509_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8 box17503_11_gram1509_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a2859285 box17503_11_gram1509_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381 box17503_11_gram1509_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a0 box17503_11_gram1509_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a0 box17503_11_gram1509_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a285 box17503_11_gram1509_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321091a421a4429393819231a92191a4a920 box17503_11_gram1509_run56_eq (box17503_11_gram1509_run64_eq))))))))

def box17503_11_gram1509 : Tree 11 := .close 67 0x93212130321091a421a4429393819231a92191a4a92021a4905290819231958032404298a28591a421a4a98293819081923182a021a04298a28591a421a4a9829381923182a021a032404298a28591a4a982a9819381923182a021a0324032a84298a285928591849381438184a082a09580431050a8a2859184908440a1a08184a082a042a0
private theorem box17503_11_gram1509_checked : box17503_11_gram1509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1505_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1509_run (by decide +kernel)

def box17503_11_gram1505 : Tree 11 := .split 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a25151a851a440a1a041 8 10 (-37184014893588) box17503_11_gram1506 box17503_11_gram1509
private theorem box17503_11_gram1505_checked : box17503_11_gram1505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1501_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1505_run box17503_11_gram1505_left_eq box17503_11_gram1505_right_eq box17503_11_gram1506_checked box17503_11_gram1509_checked

def box17503_11_gram1501 : Tree 11 := .split 6 0x90319381918484a1a0818031 1 10 (136994537865100) box17503_11_gram1502 box17503_11_gram1505
private theorem box17503_11_gram1501_checked : box17503_11_gram1501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1497_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1501_run box17503_11_gram1501_left_eq box17503_11_gram1501_right_eq box17503_11_gram1502_checked box17503_11_gram1505_checked

def box17503_11_gram1497 : Tree 11 := .split 2 0x51a4a041 1 8 (126722505192529) box17503_11_gram1498 box17503_11_gram1501
private theorem box17503_11_gram1497_checked : box17503_11_gram1497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1487_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1497_run box17503_11_gram1497_left_eq box17503_11_gram1497_right_eq box17503_11_gram1498_checked box17503_11_gram1501_checked

def box17503_11_gram1487 : Tree 11 := .split 1 0xa083 1 10 (124518222493661) box17503_11_gram1488 box17503_11_gram1497
private theorem box17503_11_gram1487_checked : box17503_11_gram1487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1486_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1487_run box17503_11_gram1487_left_eq box17503_11_gram1487_right_eq box17503_11_gram1488_checked box17503_11_gram1497_checked

private def box17503_11_gram1510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1486_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_11_gram1510_run0 : Option (Grid 11) := box17503_11_gram1510_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1510_run0_eq : (box17503_11_gram1486_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_11_gram1510_run0 := by decide +kernel

private theorem box17503_11_gram1510_run : box17503_11_gram1486_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_11_gram1510_run0 :=
  box17503_11_gram1510_run0_eq

private def box17503_11_gram1510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1510_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram1510_left : Option (Grid 11) := box17503_11_gram1510_leftRows.map Grid.ofRows
private theorem box17503_11_gram1510_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1510_run0 0 0 1 10 (124518222493661) false = box17503_11_gram1510_left := by decide +kernel

private def box17503_11_gram1510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1510_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram1510_right : Option (Grid 11) := box17503_11_gram1510_rightRows.map Grid.ofRows
private theorem box17503_11_gram1510_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1510_run0 0 0 1 10 (124518222493661) true = box17503_11_gram1510_right := by decide +kernel

private theorem box17503_11_gram1511_run : box17503_11_gram1510_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1510_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1510_left

private def box17503_11_gram1511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1510_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1511_left : Option (Grid 11) := box17503_11_gram1511_leftRows.map Grid.ofRows
private theorem box17503_11_gram1511_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1510_left 0 0 1 8 (126722505192529) false = box17503_11_gram1511_left := by decide +kernel

private def box17503_11_gram1511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1510_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1511_right : Option (Grid 11) := box17503_11_gram1511_rightRows.map Grid.ofRows
private theorem box17503_11_gram1511_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1510_left 0 0 1 8 (126722505192529) true = box17503_11_gram1511_right := by decide +kernel

private def box17503_11_gram1512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1511_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_11_gram1512_run0 : Option (Grid 11) := box17503_11_gram1512_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1512_run0_eq : (box17503_11_gram1511_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_11_gram1512_run0 := by decide +kernel

private theorem box17503_11_gram1512_run : box17503_11_gram1511_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_11_gram1512_run0 :=
  box17503_11_gram1512_run0_eq

def box17503_11_gram1512 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_11_gram1512_checked : box17503_11_gram1512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1511_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1512_run (by decide +kernel)

private def box17503_11_gram1513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1511_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_11_gram1513_run0 : Option (Grid 11) := box17503_11_gram1513_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1513_run0_eq : (box17503_11_gram1511_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_11_gram1513_run0 := by decide +kernel

private theorem box17503_11_gram1513_run : box17503_11_gram1511_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_11_gram1513_run0 :=
  box17503_11_gram1513_run0_eq

private def box17503_11_gram1513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1513_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1513_left : Option (Grid 11) := box17503_11_gram1513_leftRows.map Grid.ofRows
private theorem box17503_11_gram1513_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1513_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1513_left := by decide +kernel

private def box17503_11_gram1513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1513_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1513_right : Option (Grid 11) := box17503_11_gram1513_rightRows.map Grid.ofRows
private theorem box17503_11_gram1513_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1513_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1513_right := by decide +kernel

private def box17503_11_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1513_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a380))).map Grid.toRows)
private def box17503_11_gram1514_run0 : Option (Grid 11) := box17503_11_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1514_run0_eq : (box17503_11_gram1513_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a380)) = box17503_11_gram1514_run0 := by decide +kernel

private theorem box17503_11_gram1514_run : box17503_11_gram1513_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a380) = box17503_11_gram1514_run0 :=
  box17503_11_gram1514_run0_eq

def box17503_11_gram1514 : Tree 11 := .close 5 0x817387a187a3a381a380
private theorem box17503_11_gram1514_checked : box17503_11_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1513_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1514_run (by decide +kernel)

private def box17503_11_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1513_right.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a380))).map Grid.toRows)
private def box17503_11_gram1515_run0 : Option (Grid 11) := box17503_11_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1515_run0_eq : (box17503_11_gram1513_right.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a380)) = box17503_11_gram1515_run0 := by decide +kernel

private theorem box17503_11_gram1515_run : box17503_11_gram1513_right.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a381a380) = box17503_11_gram1515_run0 :=
  box17503_11_gram1515_run0_eq

def box17503_11_gram1515 : Tree 11 := .close 6 0x87a1873171a887a3a381a380
private theorem box17503_11_gram1515_checked : box17503_11_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1513_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1515_run (by decide +kernel)

def box17503_11_gram1513 : Tree 11 := .split 2 0xa0818031 8 10 (-12231384150710) box17503_11_gram1514 box17503_11_gram1515
private theorem box17503_11_gram1513_checked : box17503_11_gram1513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1511_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1513_run box17503_11_gram1513_left_eq box17503_11_gram1513_right_eq box17503_11_gram1514_checked box17503_11_gram1515_checked

def box17503_11_gram1511 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1512 box17503_11_gram1513
private theorem box17503_11_gram1511_checked : box17503_11_gram1511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1510_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1511_run box17503_11_gram1511_left_eq box17503_11_gram1511_right_eq box17503_11_gram1512_checked box17503_11_gram1513_checked

private def box17503_11_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1510_right.bind (run row17503Orientation.signs 5 0x904191a451a440a1a041))).map Grid.toRows)
private def box17503_11_gram1516_run0 : Option (Grid 11) := box17503_11_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1516_run0_eq : (box17503_11_gram1510_right.bind (run row17503Orientation.signs 5 0x904191a451a440a1a041)) = box17503_11_gram1516_run0 := by decide +kernel

private theorem box17503_11_gram1516_run : box17503_11_gram1510_right.bind (run row17503Orientation.signs 5 0x904191a451a440a1a041) = box17503_11_gram1516_run0 :=
  box17503_11_gram1516_run0_eq

private def box17503_11_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1516_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1516_left : Option (Grid 11) := box17503_11_gram1516_leftRows.map Grid.ofRows
private theorem box17503_11_gram1516_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1516_run0 0 0 1 8 (126722505192529) false = box17503_11_gram1516_left := by decide +kernel

private def box17503_11_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1516_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1516_right : Option (Grid 11) := box17503_11_gram1516_rightRows.map Grid.ofRows
private theorem box17503_11_gram1516_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1516_run0 0 0 1 8 (126722505192529) true = box17503_11_gram1516_right := by decide +kernel

private def box17503_11_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1516_left.bind (run row17503Orientation.signs 8 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3938121a0a310a21091a4a981a0818031))).map Grid.toRows)
private def box17503_11_gram1517_run0 : Option (Grid 11) := box17503_11_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1517_run0_eq : (box17503_11_gram1516_left.bind (run row17503Orientation.signs 8 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3938121a0a310a21091a4a981a0818031)) = box17503_11_gram1517_run0 := by decide +kernel

private def box17503_11_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1517_run0.bind (run row17503Orientation.signs 8 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3))).map Grid.toRows)
private def box17503_11_gram1517_run8 : Option (Grid 11) := box17503_11_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1517_run8_eq : (box17503_11_gram1517_run0.bind (run row17503Orientation.signs 8 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3)) = box17503_11_gram1517_run8 := by decide +kernel

private def box17503_11_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1517_run8.bind (run row17503Orientation.signs 8 0x7291976172612130612032106198729621936073))).map Grid.toRows)
private def box17503_11_gram1517_run16 : Option (Grid 11) := box17503_11_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1517_run16_eq : (box17503_11_gram1517_run8.bind (run row17503Orientation.signs 8 0x7291976172612130612032106198729621936073)) = box17503_11_gram1517_run16 := by decide +kernel

private def box17503_11_gram1517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1517_run16.bind (run row17503Orientation.signs 2 0x72919761))).map Grid.toRows)
private def box17503_11_gram1517_run24 : Option (Grid 11) := box17503_11_gram1517_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1517_run24_eq : (box17503_11_gram1517_run16.bind (run row17503Orientation.signs 2 0x72919761)) = box17503_11_gram1517_run24 := by decide +kernel

private theorem box17503_11_gram1517_run : box17503_11_gram1516_left.bind (run row17503Orientation.signs 26 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3938121a0a310a21091a4a981a0818031) = box17503_11_gram1517_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3938121a0a310a21091a4a981a0818031 box17503_11_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3 box17503_11_gram1517_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x7291976172612130612032106198729621936073 box17503_11_gram1517_run16_eq (box17503_11_gram1517_run24_eq)))

def box17503_11_gram1517 : Tree 11 := .close 26 0x72919761726121306120321061987296219360738692639282a192312130321070a887a3938121a0a310a21091a4a981a0818031
private theorem box17503_11_gram1517_checked : box17503_11_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1516_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1517_run (by decide +kernel)

private def box17503_11_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1516_right.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310438184a0403143104381403184a043104031438184a0408184a0408184a0a0818031))).map Grid.toRows)
private def box17503_11_gram1518_run0 : Option (Grid 11) := box17503_11_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1518_run0_eq : (box17503_11_gram1516_right.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310438184a0403143104381403184a043104031438184a0408184a0408184a0a0818031)) = box17503_11_gram1518_run0 := by decide +kernel

private def box17503_11_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1518_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310438184a0403143104381403184a043104031))).map Grid.toRows)
private def box17503_11_gram1518_run8 : Option (Grid 11) := box17503_11_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1518_run8_eq : (box17503_11_gram1518_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a0431040314310438184a0403143104381403184a043104031)) = box17503_11_gram1518_run8 := by decide +kernel

private def box17503_11_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1518_run8.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403143104381))).map Grid.toRows)
private def box17503_11_gram1518_run16 : Option (Grid 11) := box17503_11_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1518_run16_eq : (box17503_11_gram1518_run8.bind (run row17503Orientation.signs 8 0x403143104381403184a04310403143104381)) = box17503_11_gram1518_run16 := by decide +kernel

private def box17503_11_gram1518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1518_run16.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_11_gram1518_run24 : Option (Grid 11) := box17503_11_gram1518_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1518_run24_eq : (box17503_11_gram1518_run16.bind (run row17503Orientation.signs 1 0x4031)) = box17503_11_gram1518_run24 := by decide +kernel

private theorem box17503_11_gram1518_run : box17503_11_gram1516_right.bind (run row17503Orientation.signs 25 0x403143104381403184a0431040314310438184a0403143104381403184a043104031438184a0408184a0408184a0a0818031) = box17503_11_gram1518_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x403143104381403184a0431040314310438184a0403143104381403184a043104031438184a0408184a0408184a0a0818031 box17503_11_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x403143104381403184a0431040314310438184a0403143104381403184a043104031 box17503_11_gram1518_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x403143104381403184a04310403143104381 box17503_11_gram1518_run16_eq (box17503_11_gram1518_run24_eq)))

private def box17503_11_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1518_run24 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1518_left : Option (Grid 11) := box17503_11_gram1518_leftRows.map Grid.ofRows
private theorem box17503_11_gram1518_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1518_run24 0 0 8 10 (-12231384150710) false = box17503_11_gram1518_left := by decide +kernel

private def box17503_11_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1518_run24 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1518_right : Option (Grid 11) := box17503_11_gram1518_rightRows.map Grid.ofRows
private theorem box17503_11_gram1518_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1518_run24 0 0 8 10 (-12231384150710) true = box17503_11_gram1518_right := by decide +kernel

private def box17503_11_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1518_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram1519_run0 : Option (Grid 11) := box17503_11_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1519_run0_eq : (box17503_11_gram1518_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram1519_run0 := by decide +kernel

private theorem box17503_11_gram1519_run : box17503_11_gram1518_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_11_gram1519_run0 :=
  box17503_11_gram1519_run0_eq

private def box17503_11_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1519_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1519_left : Option (Grid 11) := box17503_11_gram1519_leftRows.map Grid.ofRows
private theorem box17503_11_gram1519_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1519_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1519_left := by decide +kernel

private def box17503_11_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1519_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1519_right : Option (Grid 11) := box17503_11_gram1519_rightRows.map Grid.ofRows
private theorem box17503_11_gram1519_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1519_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1519_right := by decide +kernel

private def box17503_11_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1519_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927671839781923172302130321070a887a1938121a0918487a3a381a081))).map Grid.toRows)
private def box17503_11_gram1520_run0 : Option (Grid 11) := box17503_11_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1520_run0_eq : (box17503_11_gram1519_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927671839781923172302130321070a887a1938121a0918487a3a381a081)) = box17503_11_gram1520_run0 := by decide +kernel

private def box17503_11_gram1520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1520_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276718397819231723021303210))).map Grid.toRows)
private def box17503_11_gram1520_run8 : Option (Grid 11) := box17503_11_gram1520_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1520_run8_eq : (box17503_11_gram1520_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276718397819231723021303210)) = box17503_11_gram1520_run8 := by decide +kernel

private def box17503_11_gram1520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1520_run8.bind (run row17503Orientation.signs 4 0x9321213032102197))).map Grid.toRows)
private def box17503_11_gram1520_run16 : Option (Grid 11) := box17503_11_gram1520_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1520_run16_eq : (box17503_11_gram1520_run8.bind (run row17503Orientation.signs 4 0x9321213032102197)) = box17503_11_gram1520_run16 := by decide +kernel

private theorem box17503_11_gram1520_run : box17503_11_gram1519_left.bind (run row17503Orientation.signs 20 0x93212130321021977296927671839781923172302130321070a887a1938121a0918487a3a381a081) = box17503_11_gram1520_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93212130321021977296927671839781923172302130321070a887a1938121a0918487a3a381a081 box17503_11_gram1520_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x932121303210219772969276718397819231723021303210 box17503_11_gram1520_run8_eq (box17503_11_gram1520_run16_eq))

def box17503_11_gram1520 : Tree 11 := .close 20 0x93212130321021977296927671839781923172302130321070a887a1938121a0918487a3a381a081
private theorem box17503_11_gram1520_checked : box17503_11_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1519_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1520_run (by decide +kernel)

private def box17503_11_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1519_right.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184a25184a0a380431051a851a440a1a041))).map Grid.toRows)
private def box17503_11_gram1521_run0 : Option (Grid 11) := box17503_11_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1521_run0_eq : (box17503_11_gram1519_right.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184a25184a0a380431051a851a440a1a041)) = box17503_11_gram1521_run0 := by decide +kernel

private def box17503_11_gram1521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1521_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184))).map Grid.toRows)
private def box17503_11_gram1521_run8 : Option (Grid 11) := box17503_11_gram1521_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1521_run8_eq : (box17503_11_gram1521_run0.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184)) = box17503_11_gram1521_run8 := by decide +kernel

private def box17503_11_gram1521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1521_run8.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0))).map Grid.toRows)
private def box17503_11_gram1521_run16 : Option (Grid 11) := box17503_11_gram1521_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1521_run16_eq : (box17503_11_gram1521_run8.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0)) = box17503_11_gram1521_run16 := by decide +kernel

private def box17503_11_gram1521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1521_run16.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a03240))).map Grid.toRows)
private def box17503_11_gram1521_run24 : Option (Grid 11) := box17503_11_gram1521_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1521_run24_eq : (box17503_11_gram1521_run16.bind (run row17503Orientation.signs 8 0x809490626032321021a442939231324021304298a28582a042a03240)) = box17503_11_gram1521_run24 := by decide +kernel

private def box17503_11_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1521_run24.bind (run row17503Orientation.signs 6 0x809490626032321021a44293))).map Grid.toRows)
private def box17503_11_gram1521_run32 : Option (Grid 11) := box17503_11_gram1521_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1521_run32_eq : (box17503_11_gram1521_run24.bind (run row17503Orientation.signs 6 0x809490626032321021a44293)) = box17503_11_gram1521_run32 := by decide +kernel

private theorem box17503_11_gram1521_run : box17503_11_gram1519_right.bind (run row17503Orientation.signs 38 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184a25184a0a380431051a851a440a1a041) = box17503_11_gram1521_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184a25184a0a380431051a851a440a1a041 box17503_11_gram1521_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184 box17503_11_gram1521_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0 box17503_11_gram1521_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x809490626032321021a442939231324021304298a28582a042a03240 box17503_11_gram1521_run24_eq (box17503_11_gram1521_run32_eq))))

def box17503_11_gram1521 : Tree 11 := .close 38 0x809490626032321021a442939231324021304298a28582a042a032404298a285923182a042a0a28582a032a0a28582a0a28582a0a285938182a09184a25184a0a380431051a851a440a1a041
private theorem box17503_11_gram1521_checked : box17503_11_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1519_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1521_run (by decide +kernel)

def box17503_11_gram1519 : Tree 11 := .split 1 0xa285 1 10 (136994537865100) box17503_11_gram1520 box17503_11_gram1521
private theorem box17503_11_gram1519_checked : box17503_11_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1518_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1519_run box17503_11_gram1519_left_eq box17503_11_gram1519_right_eq box17503_11_gram1520_checked box17503_11_gram1521_checked

private def box17503_11_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1518_right.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8a28587a3a3814381a081408184a0a380))).map Grid.toRows)
private def box17503_11_gram1522_run0 : Option (Grid 11) := box17503_11_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run0_eq : (box17503_11_gram1518_right.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8a28587a3a3814381a081408184a0a380)) = box17503_11_gram1522_run0 := by decide +kernel

private def box17503_11_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run0.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8))).map Grid.toRows)
private def box17503_11_gram1522_run8 : Option (Grid 11) := box17503_11_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run8_eq : (box17503_11_gram1522_run0.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8)) = box17503_11_gram1522_run8 := by decide +kernel

private def box17503_11_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run8.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0213043103210))).map Grid.toRows)
private def box17503_11_gram1522_run16 : Option (Grid 11) := box17503_11_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run16_eq : (box17503_11_gram1522_run8.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0213043103210)) = box17503_11_gram1522_run16 := by decide +kernel

private def box17503_11_gram1522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run16.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130))).map Grid.toRows)
private def box17503_11_gram1522_run24 : Option (Grid 11) := box17503_11_gram1522_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run24_eq : (box17503_11_gram1522_run16.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130)) = box17503_11_gram1522_run24 := by decide +kernel

private def box17503_11_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run24.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a021304310321043814031))).map Grid.toRows)
private def box17503_11_gram1522_run32 : Option (Grid 11) := box17503_11_gram1522_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run32_eq : (box17503_11_gram1522_run24.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a021304310321043814031)) = box17503_11_gram1522_run32 := by decide +kernel

private def box17503_11_gram1522_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run32.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a061204310))).map Grid.toRows)
private def box17503_11_gram1522_run40 : Option (Grid 11) := box17503_11_gram1522_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run40_eq : (box17503_11_gram1522_run32.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a061204310)) = box17503_11_gram1522_run40 := by decide +kernel

private def box17503_11_gram1522_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run40.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a064504310))).map Grid.toRows)
private def box17503_11_gram1522_run48 : Option (Grid 11) := box17503_11_gram1522_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run48_eq : (box17503_11_gram1522_run40.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a064504310)) = box17503_11_gram1522_run48 := by decide +kernel

private def box17503_11_gram1522_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run48.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a8))).map Grid.toRows)
private def box17503_11_gram1522_run56 : Option (Grid 11) := box17503_11_gram1522_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run56_eq : (box17503_11_gram1522_run48.bind (run row17503Orientation.signs 8 0x8430841043104098906243819231403184a021304310321060a8)) = box17503_11_gram1522_run56 := by decide +kernel

private def box17503_11_gram1522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1522_run56.bind (run row17503Orientation.signs 5 0x84308410431040989062))).map Grid.toRows)
private def box17503_11_gram1522_run64 : Option (Grid 11) := box17503_11_gram1522_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1522_run64_eq : (box17503_11_gram1522_run56.bind (run row17503Orientation.signs 5 0x84308410431040989062)) = box17503_11_gram1522_run64 := by decide +kernel

private theorem box17503_11_gram1522_run : box17503_11_gram1518_right.bind (run row17503Orientation.signs 69 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8a28587a3a3814381a081408184a0a380) = box17503_11_gram1522_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8a28587a3a3814381a081408184a0a380 box17503_11_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8 box17503_11_gram1522_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a0213043103210 box17503_11_gram1522_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130 box17503_11_gram1522_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a021304310321043814031 box17503_11_gram1522_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a061204310 box17503_11_gram1522_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a064504310 box17503_11_gram1522_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x8430841043104098906243819231403184a021304310321060a8 box17503_11_gram1522_run56_eq (box17503_11_gram1522_run64_eq))))))))

def box17503_11_gram1522 : Tree 11 := .close 69 0x8430841043104098906243819231403184a021304310321060a88694918493814381403184a06450431054a8918443816571403184a0612043104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a02130431032104381403184a021a0431075a851a850a8a28587a3a3814381a081408184a0a380
private theorem box17503_11_gram1522_checked : box17503_11_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1518_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1522_run (by decide +kernel)

def box17503_11_gram1518 : Tree 11 := .split 25 0x403143104381403184a0431040314310438184a0403143104381403184a043104031438184a0408184a0408184a0a0818031 8 10 (-12231384150710) box17503_11_gram1519 box17503_11_gram1522
private theorem box17503_11_gram1518_checked : box17503_11_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1516_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1518_run box17503_11_gram1518_left_eq box17503_11_gram1518_right_eq box17503_11_gram1519_checked box17503_11_gram1522_checked

def box17503_11_gram1516 : Tree 11 := .split 5 0x904191a451a440a1a041 1 8 (126722505192529) box17503_11_gram1517 box17503_11_gram1518
private theorem box17503_11_gram1516_checked : box17503_11_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1510_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1516_run box17503_11_gram1516_left_eq box17503_11_gram1516_right_eq box17503_11_gram1517_checked box17503_11_gram1518_checked

def box17503_11_gram1510 : Tree 11 := .split 1 0xa083 1 10 (124518222493661) box17503_11_gram1511 box17503_11_gram1516
private theorem box17503_11_gram1510_checked : box17503_11_gram1510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1486_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1510_run box17503_11_gram1510_left_eq box17503_11_gram1510_right_eq box17503_11_gram1511_checked box17503_11_gram1516_checked

def box17503_11_gram1486 : Tree 11 := .split 1 0x8031 8 10 (-24707699522149) box17503_11_gram1487 box17503_11_gram1510
theorem box17503_11_gram1486_checked : box17503_11_gram1486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1485_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1486_run box17503_11_gram1486_left_eq box17503_11_gram1486_right_eq box17503_11_gram1487_checked box17503_11_gram1510_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
