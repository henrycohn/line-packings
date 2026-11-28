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
private def box17503_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram420_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_12_gram421_run0 : Option (Grid 11) := box17503_12_gram421_run0Rows.map Grid.ofRows
private theorem box17503_12_gram421_run0_eq : (box17503_12_gram420_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram421_run0 := by decide +kernel

private theorem box17503_12_gram421_run : box17503_12_gram420_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram421_run0 :=
  box17503_12_gram421_run0_eq

private def box17503_12_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram421_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram421_left : Option (Grid 11) := box17503_12_gram421_leftRows.map Grid.ofRows
private theorem box17503_12_gram421_left_eq : splitChild? row17503Orientation.signs box17503_12_gram421_run0 0 0 1 10 (87961694398547) false = box17503_12_gram421_left := by decide +kernel

private def box17503_12_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram421_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram421_right : Option (Grid 11) := box17503_12_gram421_rightRows.map Grid.ofRows
private theorem box17503_12_gram421_right_eq : splitChild? row17503Orientation.signs box17503_12_gram421_run0 0 0 1 10 (87961694398547) true = box17503_12_gram421_right := by decide +kernel

private def box17503_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram421_left.bind (run row17503Orientation.signs 3 0xa031a381a371))).map Grid.toRows)
private def box17503_12_gram422_run0 : Option (Grid 11) := box17503_12_gram422_run0Rows.map Grid.ofRows
private theorem box17503_12_gram422_run0_eq : (box17503_12_gram421_left.bind (run row17503Orientation.signs 3 0xa031a381a371)) = box17503_12_gram422_run0 := by decide +kernel

private theorem box17503_12_gram422_run : box17503_12_gram421_left.bind (run row17503Orientation.signs 3 0xa031a381a371) = box17503_12_gram422_run0 :=
  box17503_12_gram422_run0_eq

private def box17503_12_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram422_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram422_left : Option (Grid 11) := box17503_12_gram422_leftRows.map Grid.ofRows
private theorem box17503_12_gram422_left_eq : splitChild? row17503Orientation.signs box17503_12_gram422_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram422_left := by decide +kernel

private def box17503_12_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram422_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram422_right : Option (Grid 11) := box17503_12_gram422_rightRows.map Grid.ofRows
private theorem box17503_12_gram422_right_eq : splitChild? row17503Orientation.signs box17503_12_gram422_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram422_right := by decide +kernel

private def box17503_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram422_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_12_gram423_run0 : Option (Grid 11) := box17503_12_gram423_run0Rows.map Grid.ofRows
private theorem box17503_12_gram423_run0_eq : (box17503_12_gram422_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_12_gram423_run0 := by decide +kernel

private theorem box17503_12_gram423_run : box17503_12_gram422_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_12_gram423_run0 :=
  box17503_12_gram423_run0_eq

private def box17503_12_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram423_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram423_left : Option (Grid 11) := box17503_12_gram423_leftRows.map Grid.ofRows
private theorem box17503_12_gram423_left_eq : splitChild? row17503Orientation.signs box17503_12_gram423_run0 0 0 1 8 (163608991697155) false = box17503_12_gram423_left := by decide +kernel

private def box17503_12_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram423_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram423_right : Option (Grid 11) := box17503_12_gram423_rightRows.map Grid.ofRows
private theorem box17503_12_gram423_right_eq : splitChild? row17503Orientation.signs box17503_12_gram423_run0 0 0 1 8 (163608991697155) true = box17503_12_gram423_right := by decide +kernel

private def box17503_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram423_left.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031215051a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_12_gram424_run0 : Option (Grid 11) := box17503_12_gram424_run0Rows.map Grid.ofRows
private theorem box17503_12_gram424_run0_eq : (box17503_12_gram423_left.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031215051a850a8918484a19381a0818031)) = box17503_12_gram424_run0 := by decide +kernel

private def box17503_12_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram424_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031))).map Grid.toRows)
private def box17503_12_gram424_run8 : Option (Grid 11) := box17503_12_gram424_run8Rows.map Grid.ofRows
private theorem box17503_12_gram424_run8_eq : (box17503_12_gram424_run0.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031)) = box17503_12_gram424_run8 := by decide +kernel

private def box17503_12_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram424_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a1))).map Grid.toRows)
private def box17503_12_gram424_run16 : Option (Grid 11) := box17503_12_gram424_run16Rows.map Grid.ofRows
private theorem box17503_12_gram424_run16_eq : (box17503_12_gram424_run8.bind (run row17503Orientation.signs 8 0x50a2a0925092905292a1a25121a0a980927690849543904397a1)) = box17503_12_gram424_run16 := by decide +kernel

private def box17503_12_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram424_run16.bind (run row17503Orientation.signs 5 0x50a2a0925092905292a1))).map Grid.toRows)
private def box17503_12_gram424_run24 : Option (Grid 11) := box17503_12_gram424_run24Rows.map Grid.ofRows
private theorem box17503_12_gram424_run24_eq : (box17503_12_gram424_run16.bind (run row17503Orientation.signs 5 0x50a2a0925092905292a1)) = box17503_12_gram424_run24 := by decide +kernel

private theorem box17503_12_gram424_run : box17503_12_gram423_left.bind (run row17503Orientation.signs 29 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031215051a850a8918484a19381a0818031) = box17503_12_gram424_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031215051a850a8918484a19381a0818031 box17503_12_gram424_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031 box17503_12_gram424_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x50a2a0925092905292a1a25121a0a980927690849543904397a1 box17503_12_gram424_run16_eq (box17503_12_gram424_run24_eq)))

def box17503_12_gram424 : Tree 11 := .close 29 0x50a2a0925092905292a1a25121a0a980927690849543904397a154a172a1a981938143814081a2519031215051a850a8918484a19381a0818031
private theorem box17503_12_gram424_checked : box17503_12_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram423_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram424_run (by decide +kernel)

private def box17503_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram423_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a251a941904151a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram425_run0 : Option (Grid 11) := box17503_12_gram425_run0Rows.map Grid.ofRows
private theorem box17503_12_gram425_run0_eq : (box17503_12_gram423_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a251a941904151a8918484a140a1a0818031)) = box17503_12_gram425_run0 := by decide +kernel

private def box17503_12_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram425_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a251))).map Grid.toRows)
private def box17503_12_gram425_run8 : Option (Grid 11) := box17503_12_gram425_run8Rows.map Grid.ofRows
private theorem box17503_12_gram425_run8_eq : (box17503_12_gram425_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a251)) = box17503_12_gram425_run8 := by decide +kernel

private def box17503_12_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram425_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_12_gram425_run16 : Option (Grid 11) := box17503_12_gram425_run16Rows.map Grid.ofRows
private theorem box17503_12_gram425_run16_eq : (box17503_12_gram425_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_12_gram425_run16 := by decide +kernel

private theorem box17503_12_gram425_run : box17503_12_gram423_right.bind (run row17503Orientation.signs 20 0xa21021a9927697a1a251725121a0a980908475a190a1a251a941904151a8918484a140a1a0818031) = box17503_12_gram425_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a1a251725121a0a980908475a190a1a251a941904151a8918484a140a1a0818031 box17503_12_gram425_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a1a251725121a0a980908475a190a1a251 box17503_12_gram425_run8_eq (box17503_12_gram425_run16_eq))

def box17503_12_gram425 : Tree 11 := .close 20 0xa21021a9927697a1a251725121a0a980908475a190a1a251a941904151a8918484a140a1a0818031
private theorem box17503_12_gram425_checked : box17503_12_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram423_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram425_run (by decide +kernel)

def box17503_12_gram423 : Tree 11 := .split 3 0x518353a8a381 1 8 (163608991697155) box17503_12_gram424 box17503_12_gram425
private theorem box17503_12_gram423_checked : box17503_12_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram422_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram423_run box17503_12_gram423_left_eq box17503_12_gram423_right_eq box17503_12_gram424_checked box17503_12_gram425_checked

private def box17503_12_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram422_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a25151a8518353a891a8918484a1a381a081))).map Grid.toRows)
private def box17503_12_gram426_run0 : Option (Grid 11) := box17503_12_gram426_run0Rows.map Grid.ofRows
private theorem box17503_12_gram426_run0_eq : (box17503_12_gram422_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a25151a8518353a891a8918484a1a381a081)) = box17503_12_gram426_run0 := by decide +kernel

private def box17503_12_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram426_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a251))).map Grid.toRows)
private def box17503_12_gram426_run8 : Option (Grid 11) := box17503_12_gram426_run8Rows.map Grid.ofRows
private theorem box17503_12_gram426_run8_eq : (box17503_12_gram426_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a251)) = box17503_12_gram426_run8 := by decide +kernel

private def box17503_12_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram426_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram426_run16 : Option (Grid 11) := box17503_12_gram426_run16Rows.map Grid.ofRows
private theorem box17503_12_gram426_run16_eq : (box17503_12_gram426_run8.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_12_gram426_run16 := by decide +kernel

private theorem box17503_12_gram426_run : box17503_12_gram422_right.bind (run row17503Orientation.signs 22 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a25151a8518353a891a8918484a1a381a081) = box17503_12_gram426_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a25151a8518353a891a8918484a1a381a081 box17503_12_gram426_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a251 box17503_12_gram426_run8_eq (box17503_12_gram426_run16_eq))

private def box17503_12_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram426_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram426_left : Option (Grid 11) := box17503_12_gram426_leftRows.map Grid.ofRows
private theorem box17503_12_gram426_left_eq : splitChild? row17503Orientation.signs box17503_12_gram426_run16 0 0 1 8 (163608991697155) false = box17503_12_gram426_left := by decide +kernel

private def box17503_12_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram426_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram426_right : Option (Grid 11) := box17503_12_gram426_rightRows.map Grid.ofRows
private theorem box17503_12_gram426_right_eq : splitChild? row17503Orientation.signs box17503_12_gram426_run16 0 0 1 8 (163608991697155) true = box17503_12_gram426_right := by decide +kernel

private def box17503_12_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram426_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a92121a09276a285918484a172a19781a081803182a021a0))).map Grid.toRows)
private def box17503_12_gram427_run0 : Option (Grid 11) := box17503_12_gram427_run0Rows.map Grid.ofRows
private theorem box17503_12_gram427_run0_eq : (box17503_12_gram426_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a92121a09276a285918484a172a19781a081803182a021a0)) = box17503_12_gram427_run0 := by decide +kernel

private def box17503_12_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram427_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a92121a09276a285))).map Grid.toRows)
private def box17503_12_gram427_run8 : Option (Grid 11) := box17503_12_gram427_run8Rows.map Grid.ofRows
private theorem box17503_12_gram427_run8_eq : (box17503_12_gram427_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a981a92121a09276a285)) = box17503_12_gram427_run8 := by decide +kernel

private def box17503_12_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram427_run8.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_12_gram427_run16 : Option (Grid 11) := box17503_12_gram427_run16Rows.map Grid.ofRows
private theorem box17503_12_gram427_run16_eq : (box17503_12_gram427_run8.bind (run row17503Orientation.signs 1 0x9762)) = box17503_12_gram427_run16 := by decide +kernel

private theorem box17503_12_gram427_run : box17503_12_gram426_left.bind (run row17503Orientation.signs 17 0x976297a192a172a1a981a92121a09276a285918484a172a19781a081803182a021a0) = box17503_12_gram427_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x976297a192a172a1a981a92121a09276a285918484a172a19781a081803182a021a0 box17503_12_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a172a1a981a92121a09276a285 box17503_12_gram427_run8_eq (box17503_12_gram427_run16_eq))

def box17503_12_gram427 : Tree 11 := .close 17 0x976297a192a172a1a981a92121a09276a285918484a172a19781a081803182a021a0
private theorem box17503_12_gram427_checked : box17503_12_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram427_run (by decide +kernel)

private def box17503_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram426_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a081))).map Grid.toRows)
private def box17503_12_gram428_run0 : Option (Grid 11) := box17503_12_gram428_run0Rows.map Grid.ofRows
private theorem box17503_12_gram428_run0_eq : (box17503_12_gram426_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a081)) = box17503_12_gram428_run0 := by decide +kernel

private def box17503_12_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram428_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram428_run8 : Option (Grid 11) := box17503_12_gram428_run8Rows.map Grid.ofRows
private theorem box17503_12_gram428_run8_eq : (box17503_12_gram428_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram428_run8 := by decide +kernel

private theorem box17503_12_gram428_run : box17503_12_gram426_right.bind (run row17503Orientation.signs 9 0x927697a192a1a981725121a0918484a1a081) = box17503_12_gram428_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a981725121a0918484a1a081 box17503_12_gram428_run0_eq (box17503_12_gram428_run8_eq)

def box17503_12_gram428 : Tree 11 := .close 9 0x927697a192a1a981725121a0918484a1a081
private theorem box17503_12_gram428_checked : box17503_12_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram426_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram428_run (by decide +kernel)

def box17503_12_gram426 : Tree 11 := .split 22 0xa28582a0a28582a0a28582a0a28582a0a28587a182a0875375a1a25151a8518353a891a8918484a1a381a081 1 8 (163608991697155) box17503_12_gram427 box17503_12_gram428
private theorem box17503_12_gram426_checked : box17503_12_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram422_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram426_run box17503_12_gram426_left_eq box17503_12_gram426_right_eq box17503_12_gram427_checked box17503_12_gram428_checked

def box17503_12_gram422 : Tree 11 := .split 3 0xa031a381a371 8 10 (-112815980040714) box17503_12_gram423 box17503_12_gram426
private theorem box17503_12_gram422_checked : box17503_12_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram421_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram422_run box17503_12_gram422_left_eq box17503_12_gram422_right_eq box17503_12_gram423_checked box17503_12_gram426_checked

private def box17503_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram421_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_12_gram429_run0 : Option (Grid 11) := box17503_12_gram429_run0Rows.map Grid.ofRows
private theorem box17503_12_gram429_run0_eq : (box17503_12_gram421_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram429_run0 := by decide +kernel

private theorem box17503_12_gram429_run : box17503_12_gram421_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram429_run0 :=
  box17503_12_gram429_run0_eq

private def box17503_12_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram429_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram429_left : Option (Grid 11) := box17503_12_gram429_leftRows.map Grid.ofRows
private theorem box17503_12_gram429_left_eq : splitChild? row17503Orientation.signs box17503_12_gram429_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram429_left := by decide +kernel

private def box17503_12_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram429_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram429_right : Option (Grid 11) := box17503_12_gram429_rightRows.map Grid.ofRows
private theorem box17503_12_gram429_right_eq : splitChild? row17503Orientation.signs box17503_12_gram429_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram429_right := by decide +kernel

private def box17503_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram429_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_12_gram430_run0 : Option (Grid 11) := box17503_12_gram430_run0Rows.map Grid.ofRows
private theorem box17503_12_gram430_run0_eq : (box17503_12_gram429_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_12_gram430_run0 := by decide +kernel

private theorem box17503_12_gram430_run : box17503_12_gram429_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_12_gram430_run0 :=
  box17503_12_gram430_run0_eq

private def box17503_12_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram430_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram430_left : Option (Grid 11) := box17503_12_gram430_leftRows.map Grid.ofRows
private theorem box17503_12_gram430_left_eq : splitChild? row17503Orientation.signs box17503_12_gram430_run0 0 0 1 8 (163608991697155) false = box17503_12_gram430_left := by decide +kernel

private def box17503_12_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram430_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram430_right : Option (Grid 11) := box17503_12_gram430_rightRows.map Grid.ofRows
private theorem box17503_12_gram430_right_eq : splitChild? row17503Orientation.signs box17503_12_gram430_run0 0 0 1 8 (163608991697155) true = box17503_12_gram430_right := by decide +kernel

private def box17503_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram430_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a2519031215051a850a8918484a140a19381a0818031))).map Grid.toRows)
private def box17503_12_gram431_run0 : Option (Grid 11) := box17503_12_gram431_run0Rows.map Grid.ofRows
private theorem box17503_12_gram431_run0_eq : (box17503_12_gram430_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a2519031215051a850a8918484a140a19381a0818031)) = box17503_12_gram431_run0 := by decide +kernel

private def box17503_12_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram431_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a25190312150))).map Grid.toRows)
private def box17503_12_gram431_run8 : Option (Grid 11) := box17503_12_gram431_run8Rows.map Grid.ofRows
private theorem box17503_12_gram431_run8_eq : (box17503_12_gram431_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a25190312150)) = box17503_12_gram431_run8 := by decide +kernel

private def box17503_12_gram431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram431_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0))).map Grid.toRows)
private def box17503_12_gram431_run16 : Option (Grid 11) := box17503_12_gram431_run16Rows.map Grid.ofRows
private theorem box17503_12_gram431_run16_eq : (box17503_12_gram431_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a1a251725182a021a0)) = box17503_12_gram431_run16 := by decide +kernel

private def box17503_12_gram431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram431_run16.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_12_gram431_run24 : Option (Grid 11) := box17503_12_gram431_run24Rows.map Grid.ofRows
private theorem box17503_12_gram431_run24_eq : (box17503_12_gram431_run16.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_12_gram431_run24 := by decide +kernel

private theorem box17503_12_gram431_run : box17503_12_gram430_left.bind (run row17503Orientation.signs 27 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a2519031215051a850a8918484a140a19381a0818031) = box17503_12_gram431_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a2519031215051a850a8918484a140a19381a0818031 box17503_12_gram431_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a25190312150 box17503_12_gram431_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28597a192a1a251725182a021a0 box17503_12_gram431_run16_eq (box17503_12_gram431_run24_eq)))

def box17503_12_gram431 : Tree 11 := .close 27 0x21a921a772969276a28597a192a1a251725182a021a0a980908475a190a1a981a2519031215051a850a8918484a140a19381a0818031
private theorem box17503_12_gram431_checked : box17503_12_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram430_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram431_run (by decide +kernel)

private def box17503_12_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram430_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a25121a075a1a25151a890a19041512091a850a840a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram432_run0 : Option (Grid 11) := box17503_12_gram432_run0Rows.map Grid.ofRows
private theorem box17503_12_gram432_run0_eq : (box17503_12_gram430_right.bind (run row17503Orientation.signs 8 0x21a0a28582a0a25121a075a1a25151a890a19041512091a850a840a1a981a0818031)) = box17503_12_gram432_run0 := by decide +kernel

private def box17503_12_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram432_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a25121a075a1a25151a890a1))).map Grid.toRows)
private def box17503_12_gram432_run8 : Option (Grid 11) := box17503_12_gram432_run8Rows.map Grid.ofRows
private theorem box17503_12_gram432_run8_eq : (box17503_12_gram432_run0.bind (run row17503Orientation.signs 8 0x21a0a28582a0a25121a075a1a25151a890a1)) = box17503_12_gram432_run8 := by decide +kernel

private def box17503_12_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram432_run8.bind (run row17503Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box17503_12_gram432_run16 : Option (Grid 11) := box17503_12_gram432_run16Rows.map Grid.ofRows
private theorem box17503_12_gram432_run16_eq : (box17503_12_gram432_run8.bind (run row17503Orientation.signs 1 0x21a0)) = box17503_12_gram432_run16 := by decide +kernel

private theorem box17503_12_gram432_run : box17503_12_gram430_right.bind (run row17503Orientation.signs 17 0x21a0a28582a0a25121a075a1a25151a890a19041512091a850a840a1a981a0818031) = box17503_12_gram432_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a0a28582a0a25121a075a1a25151a890a19041512091a850a840a1a981a0818031 box17503_12_gram432_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a0a28582a0a25121a075a1a25151a890a1 box17503_12_gram432_run8_eq (box17503_12_gram432_run16_eq))

private def box17503_12_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram432_run16 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram432_left : Option (Grid 11) := box17503_12_gram432_leftRows.map Grid.ofRows
private theorem box17503_12_gram432_left_eq : splitChild? row17503Orientation.signs box17503_12_gram432_run16 0 0 1 10 (94175265809088) false = box17503_12_gram432_left := by decide +kernel

private def box17503_12_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram432_run16 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram432_right : Option (Grid 11) := box17503_12_gram432_rightRows.map Grid.ofRows
private theorem box17503_12_gram432_right_eq : splitChild? row17503Orientation.signs box17503_12_gram432_run16 0 0 1 10 (94175265809088) true = box17503_12_gram432_right := by decide +kernel

private def box17503_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram432_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a192a170a140a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_12_gram433_run0 : Option (Grid 11) := box17503_12_gram433_run0Rows.map Grid.ofRows
private theorem box17503_12_gram433_run0_eq : (box17503_12_gram432_left.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a192a170a140a1a081a2517251a94121a0)) = box17503_12_gram433_run0 := by decide +kernel

private def box17503_12_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram433_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a1))).map Grid.toRows)
private def box17503_12_gram433_run8 : Option (Grid 11) := box17503_12_gram433_run8Rows.map Grid.ofRows
private theorem box17503_12_gram433_run8_eq : (box17503_12_gram433_run0.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a1)) = box17503_12_gram433_run8 := by decide +kernel

private def box17503_12_gram433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram433_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0))).map Grid.toRows)
private def box17503_12_gram433_run16 : Option (Grid 11) := box17503_12_gram433_run16Rows.map Grid.ofRows
private theorem box17503_12_gram433_run16_eq : (box17503_12_gram433_run8.bind (run row17503Orientation.signs 8 0x907390a270929762905297a192a19381a251725121a0)) = box17503_12_gram433_run16 := by decide +kernel

private def box17503_12_gram433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram433_run16.bind (run row17503Orientation.signs 3 0x907390a27092))).map Grid.toRows)
private def box17503_12_gram433_run24 : Option (Grid 11) := box17503_12_gram433_run24Rows.map Grid.ofRows
private theorem box17503_12_gram433_run24_eq : (box17503_12_gram433_run16.bind (run row17503Orientation.signs 3 0x907390a27092)) = box17503_12_gram433_run24 := by decide +kernel

private theorem box17503_12_gram433_run : box17503_12_gram432_left.bind (run row17503Orientation.signs 27 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a192a170a140a1a081a2517251a94121a0) = box17503_12_gram433_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a192a170a140a1a081a2517251a94121a0 box17503_12_gram433_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a1 box17503_12_gram433_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x907390a270929762905297a192a19381a251725121a0 box17503_12_gram433_run16_eq (box17503_12_gram433_run24_eq)))

def box17503_12_gram433 : Tree 11 := .close 27 0x907390a270929762905297a192a19381a251725121a0a980729692769184908497a175a184a192a170a140a1a081a2517251a94121a0
private theorem box17503_12_gram433_checked : box17503_12_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram432_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram433_run (by decide +kernel)

private def box17503_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram432_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a851a850a8a285918484a1a08182313210))).map Grid.toRows)
private def box17503_12_gram434_run0 : Option (Grid 11) := box17503_12_gram434_run0Rows.map Grid.ofRows
private theorem box17503_12_gram434_run0_eq : (box17503_12_gram432_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a851a850a8a285918484a1a08182313210)) = box17503_12_gram434_run0 := by decide +kernel

private def box17503_12_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram434_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_12_gram434_run8 : Option (Grid 11) := box17503_12_gram434_run8Rows.map Grid.ofRows
private theorem box17503_12_gram434_run8_eq : (box17503_12_gram434_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a8)) = box17503_12_gram434_run8 := by decide +kernel

private def box17503_12_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram434_run8.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9))).map Grid.toRows)
private def box17503_12_gram434_run16 : Option (Grid 11) := box17503_12_gram434_run16Rows.map Grid.ofRows
private theorem box17503_12_gram434_run16_eq : (box17503_12_gram434_run8.bind (run row17503Orientation.signs 5 0xa52121a05120a21021a9)) = box17503_12_gram434_run16 := by decide +kernel

private theorem box17503_12_gram434_run : box17503_12_gram432_right.bind (run row17503Orientation.signs 21 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a851a850a8a285918484a1a08182313210) = box17503_12_gram434_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a851a850a8a285918484a1a08182313210 box17503_12_gram434_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a8 box17503_12_gram434_run8_eq (box17503_12_gram434_run16_eq))

def box17503_12_gram434 : Tree 11 := .close 21 0xa52121a05120a21021a9927697a192a1a2517251a94121a091a851a850a8a285918484a1a08182313210
private theorem box17503_12_gram434_checked : box17503_12_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram432_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram434_run (by decide +kernel)

def box17503_12_gram432 : Tree 11 := .split 17 0x21a0a28582a0a25121a075a1a25151a890a19041512091a850a840a1a981a0818031 1 10 (94175265809088) box17503_12_gram433 box17503_12_gram434
private theorem box17503_12_gram432_checked : box17503_12_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram430_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram432_run box17503_12_gram432_left_eq box17503_12_gram432_right_eq box17503_12_gram433_checked box17503_12_gram434_checked

def box17503_12_gram430 : Tree 11 := .split 2 0xa031a381 1 8 (163608991697155) box17503_12_gram431 box17503_12_gram432
private theorem box17503_12_gram430_checked : box17503_12_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram429_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram430_run box17503_12_gram430_left_eq box17503_12_gram430_right_eq box17503_12_gram431_checked box17503_12_gram432_checked

private def box17503_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram429_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_12_gram435_run0 : Option (Grid 11) := box17503_12_gram435_run0Rows.map Grid.ofRows
private theorem box17503_12_gram435_run0_eq : (box17503_12_gram429_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_12_gram435_run0 := by decide +kernel

private theorem box17503_12_gram435_run : box17503_12_gram429_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_12_gram435_run0 :=
  box17503_12_gram435_run0_eq

private def box17503_12_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram435_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram435_left : Option (Grid 11) := box17503_12_gram435_leftRows.map Grid.ofRows
private theorem box17503_12_gram435_left_eq : splitChild? row17503Orientation.signs box17503_12_gram435_run0 0 0 1 8 (163608991697155) false = box17503_12_gram435_left := by decide +kernel

private def box17503_12_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram435_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram435_right : Option (Grid 11) := box17503_12_gram435_rightRows.map Grid.ofRows
private theorem box17503_12_gram435_right_eq : splitChild? row17503Orientation.signs box17503_12_gram435_run0 0 0 1 8 (163608991697155) true = box17503_12_gram435_right := by decide +kernel

private def box17503_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram435_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090844081a2519031215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_12_gram436_run0 : Option (Grid 11) := box17503_12_gram436_run0Rows.map Grid.ofRows
private theorem box17503_12_gram436_run0_eq : (box17503_12_gram435_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090844081a2519031215051a850a89384918484a14381a0818031)) = box17503_12_gram436_run0 := by decide +kernel

private def box17503_12_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram436_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090844081a25190312150))).map Grid.toRows)
private def box17503_12_gram436_run8 : Option (Grid 11) := box17503_12_gram436_run8Rows.map Grid.ofRows
private theorem box17503_12_gram436_run8_eq : (box17503_12_gram436_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98090844081a25190312150)) = box17503_12_gram436_run8 := by decide +kernel

private def box17503_12_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram436_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251))).map Grid.toRows)
private def box17503_12_gram436_run16 : Option (Grid 11) := box17503_12_gram436_run16Rows.map Grid.ofRows
private theorem box17503_12_gram436_run16_eq : (box17503_12_gram436_run8.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251)) = box17503_12_gram436_run16 := by decide +kernel

private theorem box17503_12_gram436_run : box17503_12_gram435_left.bind (run row17503Orientation.signs 22 0x21a77296a28597a192a1a25182a021a0a98090844081a2519031215051a850a89384918484a14381a0818031) = box17503_12_gram436_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a28597a192a1a25182a021a0a98090844081a2519031215051a850a89384918484a14381a0818031 box17503_12_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a1a25182a021a0a98090844081a25190312150 box17503_12_gram436_run8_eq (box17503_12_gram436_run16_eq))

def box17503_12_gram436 : Tree 11 := .close 22 0x21a77296a28597a192a1a25182a021a0a98090844081a2519031215051a850a89384918484a14381a0818031
private theorem box17503_12_gram436_checked : box17503_12_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram435_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram436_run (by decide +kernel)

private def box17503_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram435_right.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a25191a851a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram437_run0 : Option (Grid 11) := box17503_12_gram437_run0Rows.map Grid.ofRows
private theorem box17503_12_gram437_run0_eq : (box17503_12_gram435_right.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a25191a851a890a4918484a140a1a0818031)) = box17503_12_gram437_run0 := by decide +kernel

private def box17503_12_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram437_run0.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a251))).map Grid.toRows)
private def box17503_12_gram437_run8 : Option (Grid 11) := box17503_12_gram437_run8Rows.map Grid.ofRows
private theorem box17503_12_gram437_run8_eq : (box17503_12_gram437_run0.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a251)) = box17503_12_gram437_run8 := by decide +kernel

private def box17503_12_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram437_run8.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0))).map Grid.toRows)
private def box17503_12_gram437_run16 : Option (Grid 11) := box17503_12_gram437_run16Rows.map Grid.ofRows
private theorem box17503_12_gram437_run16_eq : (box17503_12_gram437_run8.bind (run row17503Orientation.signs 8 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0)) = box17503_12_gram437_run16 := by decide +kernel

private def box17503_12_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram437_run16.bind (run row17503Orientation.signs 6 0x4293924392a142a142a021a0))).map Grid.toRows)
private def box17503_12_gram437_run24 : Option (Grid 11) := box17503_12_gram437_run24Rows.map Grid.ofRows
private theorem box17503_12_gram437_run24_eq : (box17503_12_gram437_run16.bind (run row17503Orientation.signs 6 0x4293924392a142a142a021a0)) = box17503_12_gram437_run24 := by decide +kernel

private theorem box17503_12_gram437_run : box17503_12_gram435_right.bind (run row17503Orientation.signs 30 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a25191a851a890a4918484a140a1a0818031) = box17503_12_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a25191a851a890a4918484a140a1a0818031 box17503_12_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a251 box17503_12_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0 box17503_12_gram437_run16_eq (box17503_12_gram437_run24_eq)))

def box17503_12_gram437 : Tree 11 := .close 30 0x4293924392a142a142a021a0321021a99276a28597a1725182a021a0a980908475a190a1a98193814381a25191a851a890a4918484a140a1a0818031
private theorem box17503_12_gram437_checked : box17503_12_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram435_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram437_run (by decide +kernel)

def box17503_12_gram435 : Tree 11 := .split 2 0xa083a381 1 8 (163608991697155) box17503_12_gram436 box17503_12_gram437
private theorem box17503_12_gram435_checked : box17503_12_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram435_run box17503_12_gram435_left_eq box17503_12_gram435_right_eq box17503_12_gram436_checked box17503_12_gram437_checked

def box17503_12_gram429 : Tree 11 := .split 2 0x91a451a4 8 10 (-112815980040714) box17503_12_gram430 box17503_12_gram435
private theorem box17503_12_gram429_checked : box17503_12_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram421_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram429_run box17503_12_gram429_left_eq box17503_12_gram429_right_eq box17503_12_gram430_checked box17503_12_gram435_checked

def box17503_12_gram421 : Tree 11 := .split 1 0x8031 1 10 (87961694398547) box17503_12_gram422 box17503_12_gram429
theorem box17503_12_gram421_checked : box17503_12_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram420_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram421_run box17503_12_gram421_left_eq box17503_12_gram421_right_eq box17503_12_gram422_checked box17503_12_gram429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
