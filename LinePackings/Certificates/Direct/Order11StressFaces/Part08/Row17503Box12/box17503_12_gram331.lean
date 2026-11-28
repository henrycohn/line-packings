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
private theorem box17503_12_gram331_run : box17503_12_gram330_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram330_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram330_left

private def box17503_12_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_left 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram331_left : Option (Grid 11) := box17503_12_gram331_leftRows.map Grid.ofRows
private theorem box17503_12_gram331_left_eq : splitChild? row17503Orientation.signs box17503_12_gram330_left 0 0 8 10 (-125243122861796) false = box17503_12_gram331_left := by decide +kernel

private def box17503_12_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_left 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram331_right : Option (Grid 11) := box17503_12_gram331_rightRows.map Grid.ofRows
private theorem box17503_12_gram331_right_eq : splitChild? row17503Orientation.signs box17503_12_gram330_left 0 0 8 10 (-125243122861796) true = box17503_12_gram331_right := by decide +kernel

private def box17503_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram331_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram332_run0 : Option (Grid 11) := box17503_12_gram332_run0Rows.map Grid.ofRows
private theorem box17503_12_gram332_run0_eq : (box17503_12_gram331_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram332_run0 := by decide +kernel

private theorem box17503_12_gram332_run : box17503_12_gram331_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram332_run0 :=
  box17503_12_gram332_run0_eq

private def box17503_12_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram332_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram332_left : Option (Grid 11) := box17503_12_gram332_leftRows.map Grid.ofRows
private theorem box17503_12_gram332_left_eq : splitChild? row17503Orientation.signs box17503_12_gram332_run0 0 0 1 8 (175674654394200) false = box17503_12_gram332_left := by decide +kernel

private def box17503_12_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram332_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram332_right : Option (Grid 11) := box17503_12_gram332_rightRows.map Grid.ofRows
private theorem box17503_12_gram332_right_eq : splitChild? row17503Orientation.signs box17503_12_gram332_run0 0 0 1 8 (175674654394200) true = box17503_12_gram332_right := by decide +kernel

private def box17503_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram332_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_12_gram333_run0 : Option (Grid 11) := box17503_12_gram333_run0Rows.map Grid.ofRows
private theorem box17503_12_gram333_run0_eq : (box17503_12_gram332_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_12_gram333_run0 := by decide +kernel

private theorem box17503_12_gram333_run : box17503_12_gram332_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_12_gram333_run0 :=
  box17503_12_gram333_run0_eq

private def box17503_12_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram333_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram333_left : Option (Grid 11) := box17503_12_gram333_leftRows.map Grid.ofRows
private theorem box17503_12_gram333_left_eq : splitChild? row17503Orientation.signs box17503_12_gram333_run0 0 0 1 10 (63107408756382) false = box17503_12_gram333_left := by decide +kernel

private def box17503_12_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram333_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram333_right : Option (Grid 11) := box17503_12_gram333_rightRows.map Grid.ofRows
private theorem box17503_12_gram333_right_eq : splitChild? row17503Orientation.signs box17503_12_gram333_run0 0 0 1 10 (63107408756382) true = box17503_12_gram333_right := by decide +kernel

private def box17503_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram333_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram334_run0 : Option (Grid 11) := box17503_12_gram334_run0Rows.map Grid.ofRows
private theorem box17503_12_gram334_run0_eq : (box17503_12_gram333_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram334_run0 := by decide +kernel

private theorem box17503_12_gram334_run : box17503_12_gram333_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram334_run0 :=
  box17503_12_gram334_run0_eq

private def box17503_12_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram334_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram334_left : Option (Grid 11) := box17503_12_gram334_leftRows.map Grid.ofRows
private theorem box17503_12_gram334_left_eq : splitChild? row17503Orientation.signs box17503_12_gram334_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram334_left := by decide +kernel

private def box17503_12_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram334_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram334_right : Option (Grid 11) := box17503_12_gram334_rightRows.map Grid.ofRows
private theorem box17503_12_gram334_right_eq : splitChild? row17503Orientation.signs box17503_12_gram334_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram334_right := by decide +kernel

private def box17503_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram334_left.bind (run row17503Orientation.signs 8 0x90839381512050a882a5a285918484a1a081))).map Grid.toRows)
private def box17503_12_gram335_run0 : Option (Grid 11) := box17503_12_gram335_run0Rows.map Grid.ofRows
private theorem box17503_12_gram335_run0_eq : (box17503_12_gram334_left.bind (run row17503Orientation.signs 8 0x90839381512050a882a5a285918484a1a081)) = box17503_12_gram335_run0 := by decide +kernel

private def box17503_12_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram335_run0.bind (run row17503Orientation.signs 1 0x9083))).map Grid.toRows)
private def box17503_12_gram335_run8 : Option (Grid 11) := box17503_12_gram335_run8Rows.map Grid.ofRows
private theorem box17503_12_gram335_run8_eq : (box17503_12_gram335_run0.bind (run row17503Orientation.signs 1 0x9083)) = box17503_12_gram335_run8 := by decide +kernel

private theorem box17503_12_gram335_run : box17503_12_gram334_left.bind (run row17503Orientation.signs 9 0x90839381512050a882a5a285918484a1a081) = box17503_12_gram335_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90839381512050a882a5a285918484a1a081 box17503_12_gram335_run0_eq (box17503_12_gram335_run8_eq)

private def box17503_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram335_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram335_left : Option (Grid 11) := box17503_12_gram335_leftRows.map Grid.ofRows
private theorem box17503_12_gram335_left_eq : splitChild? row17503Orientation.signs box17503_12_gram335_run8 0 0 1 8 (163608991697155) false = box17503_12_gram335_left := by decide +kernel

private def box17503_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram335_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram335_right : Option (Grid 11) := box17503_12_gram335_rightRows.map Grid.ofRows
private theorem box17503_12_gram335_right_eq : splitChild? row17503Orientation.signs box17503_12_gram335_run8 0 0 1 8 (163608991697155) true = box17503_12_gram335_right := by decide +kernel

private def box17503_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram335_left.bind (run row17503Orientation.signs 8 0x802182a021a0a21021a9927697a172a1a25121a0a98051a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_12_gram336_run0 : Option (Grid 11) := box17503_12_gram336_run0Rows.map Grid.ofRows
private theorem box17503_12_gram336_run0_eq : (box17503_12_gram335_left.bind (run row17503Orientation.signs 8 0x802182a021a0a21021a9927697a172a1a25121a0a98051a89184908384a19381a0818031)) = box17503_12_gram336_run0 := by decide +kernel

private def box17503_12_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram336_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a21021a9927697a172a1a25121a0))).map Grid.toRows)
private def box17503_12_gram336_run8 : Option (Grid 11) := box17503_12_gram336_run8Rows.map Grid.ofRows
private theorem box17503_12_gram336_run8_eq : (box17503_12_gram336_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a21021a9927697a172a1a25121a0)) = box17503_12_gram336_run8 := by decide +kernel

private def box17503_12_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram336_run8.bind (run row17503Orientation.signs 2 0x802182a0))).map Grid.toRows)
private def box17503_12_gram336_run16 : Option (Grid 11) := box17503_12_gram336_run16Rows.map Grid.ofRows
private theorem box17503_12_gram336_run16_eq : (box17503_12_gram336_run8.bind (run row17503Orientation.signs 2 0x802182a0)) = box17503_12_gram336_run16 := by decide +kernel

private theorem box17503_12_gram336_run : box17503_12_gram335_left.bind (run row17503Orientation.signs 18 0x802182a021a0a21021a9927697a172a1a25121a0a98051a89184908384a19381a0818031) = box17503_12_gram336_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x802182a021a0a21021a9927697a172a1a25121a0a98051a89184908384a19381a0818031 box17503_12_gram336_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x802182a021a0a21021a9927697a172a1a25121a0 box17503_12_gram336_run8_eq (box17503_12_gram336_run16_eq))

def box17503_12_gram336 : Tree 11 := .close 18 0x802182a021a0a21021a9927697a172a1a25121a0a98051a89184908384a19381a0818031
private theorem box17503_12_gram336_checked : box17503_12_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram335_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram336_run (by decide +kernel)

private def box17503_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram335_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram337_run0 : Option (Grid 11) := box17503_12_gram337_run0Rows.map Grid.ofRows
private theorem box17503_12_gram337_run0_eq : (box17503_12_gram335_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031)) = box17503_12_gram337_run0 := by decide +kernel

private def box17503_12_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram337_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1))).map Grid.toRows)
private def box17503_12_gram337_run8 : Option (Grid 11) := box17503_12_gram337_run8Rows.map Grid.ofRows
private theorem box17503_12_gram337_run8_eq : (box17503_12_gram337_run0.bind (run row17503Orientation.signs 5 0xa21021a9927697a172a1)) = box17503_12_gram337_run8 := by decide +kernel

private theorem box17503_12_gram337_run : box17503_12_gram335_right.bind (run row17503Orientation.signs 13 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031) = box17503_12_gram337_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031 box17503_12_gram337_run0_eq (box17503_12_gram337_run8_eq)

def box17503_12_gram337 : Tree 11 := .close 13 0xa21021a9927697a172a1a25121a0a98051a890a1a981a0818031
private theorem box17503_12_gram337_checked : box17503_12_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram335_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram337_run (by decide +kernel)

def box17503_12_gram335 : Tree 11 := .split 9 0x90839381512050a882a5a285918484a1a081 1 8 (163608991697155) box17503_12_gram336 box17503_12_gram337
private theorem box17503_12_gram335_checked : box17503_12_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram334_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram335_run box17503_12_gram335_left_eq box17503_12_gram335_right_eq box17503_12_gram336_checked box17503_12_gram337_checked

private def box17503_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram334_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1a25151a8512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_12_gram338_run0 : Option (Grid 11) := box17503_12_gram338_run0Rows.map Grid.ofRows
private theorem box17503_12_gram338_run0_eq : (box17503_12_gram334_right.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1a25151a8512050a8a984918484a1a081)) = box17503_12_gram338_run0 := by decide +kernel

private def box17503_12_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram338_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1))).map Grid.toRows)
private def box17503_12_gram338_run8 : Option (Grid 11) := box17503_12_gram338_run8Rows.map Grid.ofRows
private theorem box17503_12_gram338_run8_eq : (box17503_12_gram338_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1)) = box17503_12_gram338_run8 := by decide +kernel

private def box17503_12_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram338_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781))).map Grid.toRows)
private def box17503_12_gram338_run16 : Option (Grid 11) := box17503_12_gram338_run16Rows.map Grid.ofRows
private theorem box17503_12_gram338_run16_eq : (box17503_12_gram338_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a941a28591a282a021a09276a2859781)) = box17503_12_gram338_run16 := by decide +kernel

private def box17503_12_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram338_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_12_gram338_run24 : Option (Grid 11) := box17503_12_gram338_run24Rows.map Grid.ofRows
private theorem box17503_12_gram338_run24_eq : (box17503_12_gram338_run16.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_12_gram338_run24 := by decide +kernel

private theorem box17503_12_gram338_run : box17503_12_gram334_right.bind (run row17503Orientation.signs 29 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1a25151a8512050a8a984918484a1a081) = box17503_12_gram338_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1a25151a8512050a8a984918484a1a081 box17503_12_gram338_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1 box17503_12_gram338_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a941a28591a282a021a09276a2859781 box17503_12_gram338_run16_eq (box17503_12_gram338_run24_eq)))

def box17503_12_gram338 : Tree 11 := .close 29 0x9276976297a192a172a1a941a28591a282a021a09276a2859781725182a021a0a28587a182a087a575a1a25151a8512050a8a984918484a1a081
private theorem box17503_12_gram338_checked : box17503_12_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram334_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram338_run (by decide +kernel)

def box17503_12_gram334 : Tree 11 := .split 1 0xa041 8 10 (-137670265682879) box17503_12_gram335 box17503_12_gram338
private theorem box17503_12_gram334_checked : box17503_12_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram333_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram334_run box17503_12_gram334_left_eq box17503_12_gram334_right_eq box17503_12_gram335_checked box17503_12_gram338_checked

private def box17503_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram333_right.bind (run row17503Orientation.signs 2 0xa041a371))).map Grid.toRows)
private def box17503_12_gram339_run0 : Option (Grid 11) := box17503_12_gram339_run0Rows.map Grid.ofRows
private theorem box17503_12_gram339_run0_eq : (box17503_12_gram333_right.bind (run row17503Orientation.signs 2 0xa041a371)) = box17503_12_gram339_run0 := by decide +kernel

private theorem box17503_12_gram339_run : box17503_12_gram333_right.bind (run row17503Orientation.signs 2 0xa041a371) = box17503_12_gram339_run0 :=
  box17503_12_gram339_run0_eq

private def box17503_12_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram339_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram339_left : Option (Grid 11) := box17503_12_gram339_leftRows.map Grid.ofRows
private theorem box17503_12_gram339_left_eq : splitChild? row17503Orientation.signs box17503_12_gram339_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram339_left := by decide +kernel

private def box17503_12_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram339_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram339_right : Option (Grid 11) := box17503_12_gram339_rightRows.map Grid.ofRows
private theorem box17503_12_gram339_right_eq : splitChild? row17503Orientation.signs box17503_12_gram339_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram339_right := by decide +kernel

private def box17503_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram339_left.bind (run row17503Orientation.signs 4 0x90839381a2859184))).map Grid.toRows)
private def box17503_12_gram340_run0 : Option (Grid 11) := box17503_12_gram340_run0Rows.map Grid.ofRows
private theorem box17503_12_gram340_run0_eq : (box17503_12_gram339_left.bind (run row17503Orientation.signs 4 0x90839381a2859184)) = box17503_12_gram340_run0 := by decide +kernel

private theorem box17503_12_gram340_run : box17503_12_gram339_left.bind (run row17503Orientation.signs 4 0x90839381a2859184) = box17503_12_gram340_run0 :=
  box17503_12_gram340_run0_eq

private def box17503_12_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram340_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram340_left : Option (Grid 11) := box17503_12_gram340_leftRows.map Grid.ofRows
private theorem box17503_12_gram340_left_eq : splitChild? row17503Orientation.signs box17503_12_gram340_run0 0 0 1 8 (163608991697155) false = box17503_12_gram340_left := by decide +kernel

private def box17503_12_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram340_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram340_right : Option (Grid 11) := box17503_12_gram340_rightRows.map Grid.ofRows
private theorem box17503_12_gram340_right_eq : splitChild? row17503Orientation.signs box17503_12_gram340_run0 0 0 1 8 (163608991697155) true = box17503_12_gram340_right := by decide +kernel

private def box17503_12_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram340_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0918484a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram341_run0 : Option (Grid 11) := box17503_12_gram341_run0Rows.map Grid.ofRows
private theorem box17503_12_gram341_run0_eq : (box17503_12_gram340_left.bind (run row17503Orientation.signs 8 0x927697a192a172a121a0a980a28590a182a0918484a1a981a0818031)) = box17503_12_gram341_run0 := by decide +kernel

private def box17503_12_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram341_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_12_gram341_run8 : Option (Grid 11) := box17503_12_gram341_run8Rows.map Grid.ofRows
private theorem box17503_12_gram341_run8_eq : (box17503_12_gram341_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a121a0a980)) = box17503_12_gram341_run8 := by decide +kernel

private theorem box17503_12_gram341_run : box17503_12_gram340_left.bind (run row17503Orientation.signs 14 0x927697a192a172a121a0a980a28590a182a0918484a1a981a0818031) = box17503_12_gram341_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a121a0a980a28590a182a0918484a1a981a0818031 box17503_12_gram341_run0_eq (box17503_12_gram341_run8_eq)

def box17503_12_gram341 : Tree 11 := .close 14 0x927697a192a172a121a0a980a28590a182a0918484a1a981a0818031
private theorem box17503_12_gram341_checked : box17503_12_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram340_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram341_run (by decide +kernel)

private def box17503_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram340_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98075a19081a25151a890a1a94121a0512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram342_run0 : Option (Grid 11) := box17503_12_gram342_run0Rows.map Grid.ofRows
private theorem box17503_12_gram342_run0_eq : (box17503_12_gram340_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98075a19081a25151a890a1a94121a0512050a8918484a1a0818031)) = box17503_12_gram342_run0 := by decide +kernel

private def box17503_12_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram342_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98075a19081a25151a890a1))).map Grid.toRows)
private def box17503_12_gram342_run8 : Option (Grid 11) := box17503_12_gram342_run8Rows.map Grid.ofRows
private theorem box17503_12_gram342_run8_eq : (box17503_12_gram342_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0a98075a19081a25151a890a1)) = box17503_12_gram342_run8 := by decide +kernel

private def box17503_12_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram342_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251))).map Grid.toRows)
private def box17503_12_gram342_run16 : Option (Grid 11) := box17503_12_gram342_run16Rows.map Grid.ofRows
private theorem box17503_12_gram342_run16_eq : (box17503_12_gram342_run8.bind (run row17503Orientation.signs 4 0x927697a192a1a251)) = box17503_12_gram342_run16 := by decide +kernel

private theorem box17503_12_gram342_run : box17503_12_gram340_right.bind (run row17503Orientation.signs 20 0x927697a192a1a251725121a0a98075a19081a25151a890a1a94121a0512050a8918484a1a0818031) = box17503_12_gram342_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927697a192a1a251725121a0a98075a19081a25151a890a1a94121a0512050a8918484a1a0818031 box17503_12_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927697a192a1a251725121a0a98075a19081a25151a890a1 box17503_12_gram342_run8_eq (box17503_12_gram342_run16_eq))

def box17503_12_gram342 : Tree 11 := .close 20 0x927697a192a1a251725121a0a98075a19081a25151a890a1a94121a0512050a8918484a1a0818031
private theorem box17503_12_gram342_checked : box17503_12_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram342_run (by decide +kernel)

def box17503_12_gram340 : Tree 11 := .split 4 0x90839381a2859184 1 8 (163608991697155) box17503_12_gram341 box17503_12_gram342
private theorem box17503_12_gram340_checked : box17503_12_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram340_run box17503_12_gram340_left_eq box17503_12_gram340_right_eq box17503_12_gram341_checked box17503_12_gram342_checked

private def box17503_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram339_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_12_gram343_run0 : Option (Grid 11) := box17503_12_gram343_run0Rows.map Grid.ofRows
private theorem box17503_12_gram343_run0_eq : (box17503_12_gram339_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_12_gram343_run0 := by decide +kernel

private theorem box17503_12_gram343_run : box17503_12_gram339_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_12_gram343_run0 :=
  box17503_12_gram343_run0_eq

private def box17503_12_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram343_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram343_left : Option (Grid 11) := box17503_12_gram343_leftRows.map Grid.ofRows
private theorem box17503_12_gram343_left_eq : splitChild? row17503Orientation.signs box17503_12_gram343_run0 0 0 1 8 (163608991697155) false = box17503_12_gram343_left := by decide +kernel

private def box17503_12_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram343_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram343_right : Option (Grid 11) := box17503_12_gram343_rightRows.map Grid.ofRows
private theorem box17503_12_gram343_right_eq : splitChild? row17503Orientation.signs box17503_12_gram343_run0 0 0 1 8 (163608991697155) true = box17503_12_gram343_right := by decide +kernel

private def box17503_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram343_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031215051a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram344_run0 : Option (Grid 11) := box17503_12_gram344_run0Rows.map Grid.ofRows
private theorem box17503_12_gram344_run0_eq : (box17503_12_gram343_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031215051a850a89384918484a1a0818031)) = box17503_12_gram344_run0 := by decide +kernel

private def box17503_12_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram344_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031))).map Grid.toRows)
private def box17503_12_gram344_run8 : Option (Grid 11) := box17503_12_gram344_run8Rows.map Grid.ofRows
private theorem box17503_12_gram344_run8_eq : (box17503_12_gram344_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031)) = box17503_12_gram344_run8 := by decide +kernel

private def box17503_12_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram344_run8.bind (run row17503Orientation.signs 7 0x905292a1a251502121a021a99276))).map Grid.toRows)
private def box17503_12_gram344_run16 : Option (Grid 11) := box17503_12_gram344_run16Rows.map Grid.ofRows
private theorem box17503_12_gram344_run16_eq : (box17503_12_gram344_run8.bind (run row17503Orientation.signs 7 0x905292a1a251502121a021a99276)) = box17503_12_gram344_run16 := by decide +kernel

private theorem box17503_12_gram344_run : box17503_12_gram343_left.bind (run row17503Orientation.signs 23 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031215051a850a89384918484a1a0818031) = box17503_12_gram344_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031215051a850a89384918484a1a0818031 box17503_12_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031 box17503_12_gram344_run8_eq (box17503_12_gram344_run16_eq))

def box17503_12_gram344 : Tree 11 := .close 23 0x905292a1a251502121a021a99276908497a172a190a1a9814081a2519031215051a850a89384918484a1a0818031
private theorem box17503_12_gram344_checked : box17503_12_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram344_run (by decide +kernel)

private def box17503_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram343_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a14081a251a941904151a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram345_run0 : Option (Grid 11) := box17503_12_gram345_run0Rows.map Grid.ofRows
private theorem box17503_12_gram345_run0_eq : (box17503_12_gram343_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a14081a251a941904151a8918484a1a0818031)) = box17503_12_gram345_run0 := by decide +kernel

private def box17503_12_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram345_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a14081))).map Grid.toRows)
private def box17503_12_gram345_run8 : Option (Grid 11) := box17503_12_gram345_run8Rows.map Grid.ofRows
private theorem box17503_12_gram345_run8_eq : (box17503_12_gram345_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a980908490a14081)) = box17503_12_gram345_run8 := by decide +kernel

private def box17503_12_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram345_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_12_gram345_run16 : Option (Grid 11) := box17503_12_gram345_run16Rows.map Grid.ofRows
private theorem box17503_12_gram345_run16_eq : (box17503_12_gram345_run8.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_12_gram345_run16 := by decide +kernel

private theorem box17503_12_gram345_run : box17503_12_gram343_right.bind (run row17503Orientation.signs 20 0x21a77296a28597a192a1a25182a021a0a980908490a14081a251a941904151a8918484a1a0818031) = box17503_12_gram345_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a1a25182a021a0a980908490a14081a251a941904151a8918484a1a0818031 box17503_12_gram345_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a25182a021a0a980908490a14081 box17503_12_gram345_run8_eq (box17503_12_gram345_run16_eq))

def box17503_12_gram345 : Tree 11 := .close 20 0x21a77296a28597a192a1a25182a021a0a980908490a14081a251a941904151a8918484a1a0818031
private theorem box17503_12_gram345_checked : box17503_12_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram343_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram345_run (by decide +kernel)

def box17503_12_gram343 : Tree 11 := .split 3 0x518353a8a381 1 8 (163608991697155) box17503_12_gram344 box17503_12_gram345
private theorem box17503_12_gram343_checked : box17503_12_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram339_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram343_run box17503_12_gram343_left_eq box17503_12_gram343_right_eq box17503_12_gram344_checked box17503_12_gram345_checked

def box17503_12_gram339 : Tree 11 := .split 2 0xa041a371 8 10 (-137670265682879) box17503_12_gram340 box17503_12_gram343
private theorem box17503_12_gram339_checked : box17503_12_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram333_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram339_run box17503_12_gram339_left_eq box17503_12_gram339_right_eq box17503_12_gram340_checked box17503_12_gram343_checked

def box17503_12_gram333 : Tree 11 := .split 4 0x4031438184a18031 1 10 (63107408756382) box17503_12_gram334 box17503_12_gram339
private theorem box17503_12_gram333_checked : box17503_12_gram333.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram332_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram333_run box17503_12_gram333_left_eq box17503_12_gram333_right_eq box17503_12_gram334_checked box17503_12_gram339_checked

private def box17503_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram332_right.bind (run row17503Orientation.signs 2 0xa0818431))).map Grid.toRows)
private def box17503_12_gram346_run0 : Option (Grid 11) := box17503_12_gram346_run0Rows.map Grid.ofRows
private theorem box17503_12_gram346_run0_eq : (box17503_12_gram332_right.bind (run row17503Orientation.signs 2 0xa0818431)) = box17503_12_gram346_run0 := by decide +kernel

private theorem box17503_12_gram346_run : box17503_12_gram332_right.bind (run row17503Orientation.signs 2 0xa0818431) = box17503_12_gram346_run0 :=
  box17503_12_gram346_run0_eq

private def box17503_12_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram346_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram346_left : Option (Grid 11) := box17503_12_gram346_leftRows.map Grid.ofRows
private theorem box17503_12_gram346_left_eq : splitChild? row17503Orientation.signs box17503_12_gram346_run0 0 0 1 10 (63107408756382) false = box17503_12_gram346_left := by decide +kernel

private def box17503_12_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram346_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram346_right : Option (Grid 11) := box17503_12_gram346_rightRows.map Grid.ofRows
private theorem box17503_12_gram346_right_eq : splitChild? row17503Orientation.signs box17503_12_gram346_run0 0 0 1 10 (63107408756382) true = box17503_12_gram346_right := by decide +kernel

private def box17503_12_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram346_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1))).map Grid.toRows)
private def box17503_12_gram347_run0 : Option (Grid 11) := box17503_12_gram347_run0Rows.map Grid.ofRows
private theorem box17503_12_gram347_run0_eq : (box17503_12_gram346_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1)) = box17503_12_gram347_run0 := by decide +kernel

private theorem box17503_12_gram347_run : box17503_12_gram346_left.bind (run row17503Orientation.signs 7 0xa041403143819041918484a140a1) = box17503_12_gram347_run0 :=
  box17503_12_gram347_run0_eq

private def box17503_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram347_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram347_left : Option (Grid 11) := box17503_12_gram347_leftRows.map Grid.ofRows
private theorem box17503_12_gram347_left_eq : splitChild? row17503Orientation.signs box17503_12_gram347_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram347_left := by decide +kernel

private def box17503_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram347_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram347_right : Option (Grid 11) := box17503_12_gram347_rightRows.map Grid.ofRows
private theorem box17503_12_gram347_right_eq : splitChild? row17503Orientation.signs box17503_12_gram347_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram347_right := by decide +kernel

private def box17503_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram347_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram348_run0 : Option (Grid 11) := box17503_12_gram348_run0Rows.map Grid.ofRows
private theorem box17503_12_gram348_run0_eq : (box17503_12_gram347_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram348_run0 := by decide +kernel

private theorem box17503_12_gram348_run : box17503_12_gram347_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram348_run0 :=
  box17503_12_gram348_run0_eq

private def box17503_12_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram348_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram348_left : Option (Grid 11) := box17503_12_gram348_leftRows.map Grid.ofRows
private theorem box17503_12_gram348_left_eq : splitChild? row17503Orientation.signs box17503_12_gram348_run0 0 0 1 8 (187740317091245) false = box17503_12_gram348_left := by decide +kernel

private def box17503_12_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram348_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram348_right : Option (Grid 11) := box17503_12_gram348_rightRows.map Grid.ofRows
private theorem box17503_12_gram348_right_eq : splitChild? row17503Orientation.signs box17503_12_gram348_run0 0 0 1 8 (187740317091245) true = box17503_12_gram348_right := by decide +kernel

private def box17503_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram348_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031))).map Grid.toRows)
private def box17503_12_gram349_run0 : Option (Grid 11) := box17503_12_gram349_run0Rows.map Grid.ofRows
private theorem box17503_12_gram349_run0_eq : (box17503_12_gram348_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031)) = box17503_12_gram349_run0 := by decide +kernel

private def box17503_12_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram349_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980))).map Grid.toRows)
private def box17503_12_gram349_run8 : Option (Grid 11) := box17503_12_gram349_run8Rows.map Grid.ofRows
private theorem box17503_12_gram349_run8_eq : (box17503_12_gram349_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980)) = box17503_12_gram349_run8 := by decide +kernel

private def box17503_12_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram349_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251))).map Grid.toRows)
private def box17503_12_gram349_run16 : Option (Grid 11) := box17503_12_gram349_run16Rows.map Grid.ofRows
private theorem box17503_12_gram349_run16_eq : (box17503_12_gram349_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a172a1a251)) = box17503_12_gram349_run16 := by decide +kernel

private theorem box17503_12_gram349_run : box17503_12_gram348_left.bind (run row17503Orientation.signs 22 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031) = box17503_12_gram349_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031 box17503_12_gram349_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980 box17503_12_gram349_run8_eq (box17503_12_gram349_run16_eq))

def box17503_12_gram349 : Tree 11 := .close 22 0xa21021a9927697a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031
private theorem box17503_12_gram349_checked : box17503_12_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram348_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram349_run (by decide +kernel)

private def box17503_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram348_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_12_gram350_run0 : Option (Grid 11) := box17503_12_gram350_run0Rows.map Grid.ofRows
private theorem box17503_12_gram350_run0_eq : (box17503_12_gram348_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_12_gram350_run0 := by decide +kernel

private def box17503_12_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram350_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_12_gram350_run8 : Option (Grid 11) := box17503_12_gram350_run8Rows.map Grid.ofRows
private theorem box17503_12_gram350_run8_eq : (box17503_12_gram350_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_12_gram350_run8 := by decide +kernel

private theorem box17503_12_gram350_run : box17503_12_gram348_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_12_gram350_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_12_gram350_run0_eq (box17503_12_gram350_run8_eq)

def box17503_12_gram350 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_12_gram350_checked : box17503_12_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram348_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram350_run (by decide +kernel)

def box17503_12_gram348 : Tree 11 := .split 1 0xa285 1 8 (187740317091245) box17503_12_gram349 box17503_12_gram350
private theorem box17503_12_gram348_checked : box17503_12_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram347_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram348_run box17503_12_gram348_left_eq box17503_12_gram348_right_eq box17503_12_gram349_checked box17503_12_gram350_checked

private theorem box17503_12_gram351_run : box17503_12_gram347_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram347_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram347_right

private def box17503_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram347_right 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram351_left : Option (Grid 11) := box17503_12_gram351_leftRows.map Grid.ofRows
private theorem box17503_12_gram351_left_eq : splitChild? row17503Orientation.signs box17503_12_gram347_right 0 0 1 8 (187740317091245) false = box17503_12_gram351_left := by decide +kernel

private def box17503_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram347_right 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram351_right : Option (Grid 11) := box17503_12_gram351_rightRows.map Grid.ofRows
private theorem box17503_12_gram351_right_eq : splitChild? row17503Orientation.signs box17503_12_gram347_right 0 0 1 8 (187740317091245) true = box17503_12_gram351_right := by decide +kernel

private def box17503_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram351_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0512050a8918484a140a1a981a0818031))).map Grid.toRows)
private def box17503_12_gram352_run0 : Option (Grid 11) := box17503_12_gram352_run0Rows.map Grid.ofRows
private theorem box17503_12_gram352_run0_eq : (box17503_12_gram351_left.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0512050a8918484a140a1a981a0818031)) = box17503_12_gram352_run0 := by decide +kernel

private def box17503_12_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram352_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0))).map Grid.toRows)
private def box17503_12_gram352_run8 : Option (Grid 11) := box17503_12_gram352_run8Rows.map Grid.ofRows
private theorem box17503_12_gram352_run8_eq : (box17503_12_gram352_run0.bind (run row17503Orientation.signs 8 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0)) = box17503_12_gram352_run8 := by decide +kernel

private def box17503_12_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram352_run8.bind (run row17503Orientation.signs 5 0x729697a192a1a2517251))).map Grid.toRows)
private def box17503_12_gram352_run16 : Option (Grid 11) := box17503_12_gram352_run16Rows.map Grid.ofRows
private theorem box17503_12_gram352_run16_eq : (box17503_12_gram352_run8.bind (run row17503Orientation.signs 5 0x729697a192a1a2517251)) = box17503_12_gram352_run16 := by decide +kernel

private theorem box17503_12_gram352_run : box17503_12_gram351_left.bind (run row17503Orientation.signs 21 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0512050a8918484a140a1a981a0818031) = box17503_12_gram352_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0512050a8918484a140a1a981a0818031 box17503_12_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0 box17503_12_gram352_run8_eq (box17503_12_gram352_run16_eq))

def box17503_12_gram352 : Tree 11 := .close 21 0x729697a192a1a251725121a0a98075a1a25151a8908490a121a0512050a8918484a140a1a981a0818031
private theorem box17503_12_gram352_checked : box17503_12_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram352_run (by decide +kernel)

private def box17503_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram351_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a884a190a140a1a9814381a08184318031))).map Grid.toRows)
private def box17503_12_gram353_run0 : Option (Grid 11) := box17503_12_gram353_run0Rows.map Grid.ofRows
private theorem box17503_12_gram353_run0_eq : (box17503_12_gram351_right.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a884a190a140a1a9814381a08184318031)) = box17503_12_gram353_run0 := by decide +kernel

private def box17503_12_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram353_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a8))).map Grid.toRows)
private def box17503_12_gram353_run8 : Option (Grid 11) := box17503_12_gram353_run8Rows.map Grid.ofRows
private theorem box17503_12_gram353_run8_eq : (box17503_12_gram353_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a8)) = box17503_12_gram353_run8 := by decide +kernel

private def box17503_12_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram353_run8.bind (run row17503Orientation.signs 7 0x512021a950a8927697a172a1a251))).map Grid.toRows)
private def box17503_12_gram353_run16 : Option (Grid 11) := box17503_12_gram353_run16Rows.map Grid.ofRows
private theorem box17503_12_gram353_run16_eq : (box17503_12_gram353_run8.bind (run row17503Orientation.signs 7 0x512021a950a8927697a172a1a251)) = box17503_12_gram353_run16 := by decide +kernel

private theorem box17503_12_gram353_run : box17503_12_gram351_right.bind (run row17503Orientation.signs 23 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a884a190a140a1a9814381a08184318031) = box17503_12_gram353_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a884a190a140a1a9814381a08184318031 box17503_12_gram353_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a8 box17503_12_gram353_run8_eq (box17503_12_gram353_run16_eq))

def box17503_12_gram353 : Tree 11 := .close 23 0x512021a950a8927697a172a1a25121a0a98051a89084a0414031512050a884a190a140a1a9814381a08184318031
private theorem box17503_12_gram353_checked : box17503_12_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram351_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram353_run (by decide +kernel)

def box17503_12_gram351 : Tree 11 := .split 0 0x0 1 8 (187740317091245) box17503_12_gram352 box17503_12_gram353
private theorem box17503_12_gram351_checked : box17503_12_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram347_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram351_run box17503_12_gram351_left_eq box17503_12_gram351_right_eq box17503_12_gram352_checked box17503_12_gram353_checked

def box17503_12_gram347 : Tree 11 := .split 7 0xa041403143819041918484a140a1 8 10 (-137670265682879) box17503_12_gram348 box17503_12_gram351
private theorem box17503_12_gram347_checked : box17503_12_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram346_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram347_run box17503_12_gram347_left_eq box17503_12_gram347_right_eq box17503_12_gram348_checked box17503_12_gram351_checked

private def box17503_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram346_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_12_gram354_run0 : Option (Grid 11) := box17503_12_gram354_run0Rows.map Grid.ofRows
private theorem box17503_12_gram354_run0_eq : (box17503_12_gram346_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_12_gram354_run0 := by decide +kernel

private theorem box17503_12_gram354_run : box17503_12_gram346_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_12_gram354_run0 :=
  box17503_12_gram354_run0_eq

private def box17503_12_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram354_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram354_left : Option (Grid 11) := box17503_12_gram354_leftRows.map Grid.ofRows
private theorem box17503_12_gram354_left_eq : splitChild? row17503Orientation.signs box17503_12_gram354_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram354_left := by decide +kernel

private def box17503_12_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram354_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram354_right : Option (Grid 11) := box17503_12_gram354_rightRows.map Grid.ofRows
private theorem box17503_12_gram354_right_eq : splitChild? row17503Orientation.signs box17503_12_gram354_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram354_right := by decide +kernel

private def box17503_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram354_left.bind (run row17503Orientation.signs 8 0xa341a041403132104381a94121a091a8a28584a1a081))).map Grid.toRows)
private def box17503_12_gram355_run0 : Option (Grid 11) := box17503_12_gram355_run0Rows.map Grid.ofRows
private theorem box17503_12_gram355_run0_eq : (box17503_12_gram354_left.bind (run row17503Orientation.signs 8 0xa341a041403132104381a94121a091a8a28584a1a081)) = box17503_12_gram355_run0 := by decide +kernel

private def box17503_12_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram355_run0.bind (run row17503Orientation.signs 3 0xa341a0414031))).map Grid.toRows)
private def box17503_12_gram355_run8 : Option (Grid 11) := box17503_12_gram355_run8Rows.map Grid.ofRows
private theorem box17503_12_gram355_run8_eq : (box17503_12_gram355_run0.bind (run row17503Orientation.signs 3 0xa341a0414031)) = box17503_12_gram355_run8 := by decide +kernel

private theorem box17503_12_gram355_run : box17503_12_gram354_left.bind (run row17503Orientation.signs 11 0xa341a041403132104381a94121a091a8a28584a1a081) = box17503_12_gram355_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa341a041403132104381a94121a091a8a28584a1a081 box17503_12_gram355_run0_eq (box17503_12_gram355_run8_eq)

private def box17503_12_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram355_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram355_left : Option (Grid 11) := box17503_12_gram355_leftRows.map Grid.ofRows
private theorem box17503_12_gram355_left_eq : splitChild? row17503Orientation.signs box17503_12_gram355_run8 0 0 1 8 (187740317091245) false = box17503_12_gram355_left := by decide +kernel

private def box17503_12_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram355_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram355_right : Option (Grid 11) := box17503_12_gram355_rightRows.map Grid.ofRows
private theorem box17503_12_gram355_right_eq : splitChild? row17503Orientation.signs box17503_12_gram355_run8 0 0 1 8 (187740317091245) true = box17503_12_gram355_right := by decide +kernel

private def box17503_12_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram355_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a851a850a884a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram356_run0 : Option (Grid 11) := box17503_12_gram356_run0Rows.map Grid.ofRows
private theorem box17503_12_gram356_run0_eq : (box17503_12_gram355_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a851a850a884a1a38193814381a0818031)) = box17503_12_gram356_run0 := by decide +kernel

private def box17503_12_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram356_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a8))).map Grid.toRows)
private def box17503_12_gram356_run8 : Option (Grid 11) := box17503_12_gram356_run8Rows.map Grid.ofRows
private theorem box17503_12_gram356_run8_eq : (box17503_12_gram356_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a8)) = box17503_12_gram356_run8 := by decide +kernel

private def box17503_12_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram356_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a2859543))).map Grid.toRows)
private def box17503_12_gram356_run16 : Option (Grid 11) := box17503_12_gram356_run16Rows.map Grid.ofRows
private theorem box17503_12_gram356_run16_eq : (box17503_12_gram356_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251823121a032105198a2859543)) = box17503_12_gram356_run16 := by decide +kernel

private def box17503_12_gram356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram356_run16.bind (run row17503Orientation.signs 4 0x21a77296a28597a1))).map Grid.toRows)
private def box17503_12_gram356_run24 : Option (Grid 11) := box17503_12_gram356_run24Rows.map Grid.ofRows
private theorem box17503_12_gram356_run24_eq : (box17503_12_gram356_run16.bind (run row17503Orientation.signs 4 0x21a77296a28597a1)) = box17503_12_gram356_run24 := by decide +kernel

private theorem box17503_12_gram356_run : box17503_12_gram355_left.bind (run row17503Orientation.signs 28 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a851a850a884a1a38193814381a0818031) = box17503_12_gram356_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a851a850a884a1a38193814381a0818031 box17503_12_gram356_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a8 box17503_12_gram356_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28597a192a1a251823121a032105198a2859543 box17503_12_gram356_run16_eq (box17503_12_gram356_run24_eq)))

def box17503_12_gram356 : Tree 11 := .close 28 0x21a77296a28597a192a1a251823121a032105198a285954354a14381a0418231403121a0512053a851a850a884a1a38193814381a0818031
private theorem box17503_12_gram356_checked : box17503_12_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram356_run (by decide +kernel)

private def box17503_12_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram355_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031))).map Grid.toRows)
private def box17503_12_gram357_run0 : Option (Grid 11) := box17503_12_gram357_run0Rows.map Grid.ofRows
private theorem box17503_12_gram357_run0_eq : (box17503_12_gram355_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031)) = box17503_12_gram357_run0 := by decide +kernel

private def box17503_12_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram357_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_12_gram357_run8 : Option (Grid 11) := box17503_12_gram357_run8Rows.map Grid.ofRows
private theorem box17503_12_gram357_run8_eq : (box17503_12_gram357_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_12_gram357_run8 := by decide +kernel

private theorem box17503_12_gram357_run : box17503_12_gram355_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031) = box17503_12_gram357_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031 box17503_12_gram357_run0_eq (box17503_12_gram357_run8_eq)

def box17503_12_gram357 : Tree 11 := .close 15 0x927697a192a172a1a25121a05120a21051a850a8918484a1a08184318031
private theorem box17503_12_gram357_checked : box17503_12_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram357_run (by decide +kernel)

def box17503_12_gram355 : Tree 11 := .split 11 0xa341a041403132104381a94121a091a8a28584a1a081 1 8 (187740317091245) box17503_12_gram356 box17503_12_gram357
private theorem box17503_12_gram355_checked : box17503_12_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram354_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram355_run box17503_12_gram355_left_eq box17503_12_gram355_right_eq box17503_12_gram356_checked box17503_12_gram357_checked

private def box17503_12_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram354_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_12_gram358_run0 : Option (Grid 11) := box17503_12_gram358_run0Rows.map Grid.ofRows
private theorem box17503_12_gram358_run0_eq : (box17503_12_gram354_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_12_gram358_run0 := by decide +kernel

private theorem box17503_12_gram358_run : box17503_12_gram354_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_12_gram358_run0 :=
  box17503_12_gram358_run0_eq

private def box17503_12_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram358_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram358_left : Option (Grid 11) := box17503_12_gram358_leftRows.map Grid.ofRows
private theorem box17503_12_gram358_left_eq : splitChild? row17503Orientation.signs box17503_12_gram358_run0 0 0 1 8 (187740317091245) false = box17503_12_gram358_left := by decide +kernel

private def box17503_12_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram358_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram358_right : Option (Grid 11) := box17503_12_gram358_rightRows.map Grid.ofRows
private theorem box17503_12_gram358_right_eq : splitChild? row17503Orientation.signs box17503_12_gram358_run0 0 0 1 8 (187740317091245) true = box17503_12_gram358_right := by decide +kernel

private def box17503_12_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram358_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a821a0512050a8a0818031))).map Grid.toRows)
private def box17503_12_gram359_run0 : Option (Grid 11) := box17503_12_gram359_run0Rows.map Grid.ofRows
private theorem box17503_12_gram359_run0_eq : (box17503_12_gram358_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a075a1a25151a821a0512050a8a0818031)) = box17503_12_gram359_run0 := by decide +kernel

private def box17503_12_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram359_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0))).map Grid.toRows)
private def box17503_12_gram359_run8 : Option (Grid 11) := box17503_12_gram359_run8Rows.map Grid.ofRows
private theorem box17503_12_gram359_run8_eq : (box17503_12_gram359_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a251725121a0)) = box17503_12_gram359_run8 := by decide +kernel

private def box17503_12_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram359_run8.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_12_gram359_run16 : Option (Grid 11) := box17503_12_gram359_run16Rows.map Grid.ofRows
private theorem box17503_12_gram359_run16_eq : (box17503_12_gram359_run8.bind (run row17503Orientation.signs 1 0xa521)) = box17503_12_gram359_run16 := by decide +kernel

private theorem box17503_12_gram359_run : box17503_12_gram358_left.bind (run row17503Orientation.signs 17 0xa52121a05120a21021a99276a251725121a075a1a25151a821a0512050a8a0818031) = box17503_12_gram359_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a99276a251725121a075a1a25151a821a0512050a8a0818031 box17503_12_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a99276a251725121a0 box17503_12_gram359_run8_eq (box17503_12_gram359_run16_eq))

def box17503_12_gram359 : Tree 11 := .close 17 0xa52121a05120a21021a99276a251725121a075a1a25151a821a0512050a8a0818031
private theorem box17503_12_gram359_checked : box17503_12_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram359_run (by decide +kernel)

private def box17503_12_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram358_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram360_run0 : Option (Grid 11) := box17503_12_gram360_run0Rows.map Grid.ofRows
private theorem box17503_12_gram360_run0_eq : (box17503_12_gram358_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031)) = box17503_12_gram360_run0 := by decide +kernel

private def box17503_12_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram360_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a384))).map Grid.toRows)
private def box17503_12_gram360_run8 : Option (Grid 11) := box17503_12_gram360_run8Rows.map Grid.ofRows
private theorem box17503_12_gram360_run8_eq : (box17503_12_gram360_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a384)) = box17503_12_gram360_run8 := by decide +kernel

private def box17503_12_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram360_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041))).map Grid.toRows)
private def box17503_12_gram360_run16 : Option (Grid 11) := box17503_12_gram360_run16Rows.map Grid.ofRows
private theorem box17503_12_gram360_run16_eq : (box17503_12_gram360_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041)) = box17503_12_gram360_run16 := by decide +kernel

private def box17503_12_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram360_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a03210))).map Grid.toRows)
private def box17503_12_gram360_run24 : Option (Grid 11) := box17503_12_gram360_run24Rows.map Grid.ofRows
private theorem box17503_12_gram360_run24_eq : (box17503_12_gram360_run16.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a28572a1a251823121a03210)) = box17503_12_gram360_run24 := by decide +kernel

private def box17503_12_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram360_run24.bind (run row17503Orientation.signs 4 0xa25121a05120a210))).map Grid.toRows)
private def box17503_12_gram360_run32 : Option (Grid 11) := box17503_12_gram360_run32Rows.map Grid.ofRows
private theorem box17503_12_gram360_run32_eq : (box17503_12_gram360_run24.bind (run row17503Orientation.signs 4 0xa25121a05120a210)) = box17503_12_gram360_run32 := by decide +kernel

private theorem box17503_12_gram360_run : box17503_12_gram358_right.bind (run row17503Orientation.signs 36 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031) = box17503_12_gram360_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031 box17503_12_gram360_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a384 box17503_12_gram360_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041 box17503_12_gram360_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a05120a21021a99276a28572a1a251823121a03210 box17503_12_gram360_run24_eq (box17503_12_gram360_run32_eq))))

def box17503_12_gram360 : Tree 11 := .close 36 0xa25121a05120a21021a99276a28572a1a251823121a032105198954397a154a14381a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031
private theorem box17503_12_gram360_checked : box17503_12_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram358_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram360_run (by decide +kernel)

def box17503_12_gram358 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (187740317091245) box17503_12_gram359 box17503_12_gram360
private theorem box17503_12_gram358_checked : box17503_12_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram354_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram358_run box17503_12_gram358_left_eq box17503_12_gram358_right_eq box17503_12_gram359_checked box17503_12_gram360_checked

def box17503_12_gram354 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-137670265682879) box17503_12_gram355 box17503_12_gram358
private theorem box17503_12_gram354_checked : box17503_12_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram346_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram354_run box17503_12_gram354_left_eq box17503_12_gram354_right_eq box17503_12_gram355_checked box17503_12_gram358_checked

def box17503_12_gram346 : Tree 11 := .split 2 0xa0818431 1 10 (63107408756382) box17503_12_gram347 box17503_12_gram354
private theorem box17503_12_gram346_checked : box17503_12_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram332_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram346_run box17503_12_gram346_left_eq box17503_12_gram346_right_eq box17503_12_gram347_checked box17503_12_gram354_checked

def box17503_12_gram332 : Tree 11 := .split 1 0xa285 1 8 (175674654394200) box17503_12_gram333 box17503_12_gram346
private theorem box17503_12_gram332_checked : box17503_12_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram331_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram332_run box17503_12_gram332_left_eq box17503_12_gram332_right_eq box17503_12_gram333_checked box17503_12_gram346_checked

private theorem box17503_12_gram361_run : box17503_12_gram331_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram331_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram331_right

private def box17503_12_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram331_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram361_left : Option (Grid 11) := box17503_12_gram361_leftRows.map Grid.ofRows
private theorem box17503_12_gram361_left_eq : splitChild? row17503Orientation.signs box17503_12_gram331_right 0 0 1 8 (175674654394200) false = box17503_12_gram361_left := by decide +kernel

private def box17503_12_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram331_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram361_right : Option (Grid 11) := box17503_12_gram361_rightRows.map Grid.ofRows
private theorem box17503_12_gram361_right_eq : splitChild? row17503Orientation.signs box17503_12_gram331_right 0 0 1 8 (175674654394200) true = box17503_12_gram361_right := by decide +kernel

private def box17503_12_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram361_left.bind (run row17503Orientation.signs 6 0x5183408153a884a1a3818031))).map Grid.toRows)
private def box17503_12_gram362_run0 : Option (Grid 11) := box17503_12_gram362_run0Rows.map Grid.ofRows
private theorem box17503_12_gram362_run0_eq : (box17503_12_gram361_left.bind (run row17503Orientation.signs 6 0x5183408153a884a1a3818031)) = box17503_12_gram362_run0 := by decide +kernel

private theorem box17503_12_gram362_run : box17503_12_gram361_left.bind (run row17503Orientation.signs 6 0x5183408153a884a1a3818031) = box17503_12_gram362_run0 :=
  box17503_12_gram362_run0_eq

private def box17503_12_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram362_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram362_left : Option (Grid 11) := box17503_12_gram362_leftRows.map Grid.ofRows
private theorem box17503_12_gram362_left_eq : splitChild? row17503Orientation.signs box17503_12_gram362_run0 0 0 1 10 (63107408756382) false = box17503_12_gram362_left := by decide +kernel

private def box17503_12_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram362_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram362_right : Option (Grid 11) := box17503_12_gram362_rightRows.map Grid.ofRows
private theorem box17503_12_gram362_right_eq : splitChild? row17503Orientation.signs box17503_12_gram362_run0 0 0 1 10 (63107408756382) true = box17503_12_gram362_right := by decide +kernel

private def box17503_12_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram362_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a175a8918487a384a1a381a081a371a041))).map Grid.toRows)
private def box17503_12_gram363_run0 : Option (Grid 11) := box17503_12_gram363_run0Rows.map Grid.ofRows
private theorem box17503_12_gram363_run0_eq : (box17503_12_gram362_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a175a8918487a384a1a381a081a371a041)) = box17503_12_gram363_run0 := by decide +kernel

private def box17503_12_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram363_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a1))).map Grid.toRows)
private def box17503_12_gram363_run8 : Option (Grid 11) := box17503_12_gram363_run8Rows.map Grid.ofRows
private theorem box17503_12_gram363_run8_eq : (box17503_12_gram363_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a1)) = box17503_12_gram363_run8 := by decide +kernel

private def box17503_12_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram363_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a0))).map Grid.toRows)
private def box17503_12_gram363_run16 : Option (Grid 11) := box17503_12_gram363_run16Rows.map Grid.ofRows
private theorem box17503_12_gram363_run16_eq : (box17503_12_gram363_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a0)) = box17503_12_gram363_run16 := by decide +kernel

private def box17503_12_gram363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram363_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a172514251))).map Grid.toRows)
private def box17503_12_gram363_run24 : Option (Grid 11) := box17503_12_gram363_run24Rows.map Grid.ofRows
private theorem box17503_12_gram363_run24_eq : (box17503_12_gram363_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a172514251)) = box17503_12_gram363_run24 := by decide +kernel

private def box17503_12_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram363_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2))).map Grid.toRows)
private def box17503_12_gram363_run32 : Option (Grid 11) := box17503_12_gram363_run32Rows.map Grid.ofRows
private theorem box17503_12_gram363_run32_eq : (box17503_12_gram363_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a941a92121a042989276a28591a2)) = box17503_12_gram363_run32 := by decide +kernel

private def box17503_12_gram363_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram363_run32.bind (run row17503Orientation.signs 2 0xa94292a1))).map Grid.toRows)
private def box17503_12_gram363_run40 : Option (Grid 11) := box17503_12_gram363_run40Rows.map Grid.ofRows
private theorem box17503_12_gram363_run40_eq : (box17503_12_gram363_run32.bind (run row17503Orientation.signs 2 0xa94292a1)) = box17503_12_gram363_run40 := by decide +kernel

private theorem box17503_12_gram363_run : box17503_12_gram362_left.bind (run row17503Orientation.signs 42 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a175a8918487a384a1a381a081a371a041) = box17503_12_gram363_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a175a8918487a384a1a381a081a371a041 box17503_12_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a1 box17503_12_gram363_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a0 box17503_12_gram363_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a172514251 box17503_12_gram363_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa94292a142a1a941a92121a042989276a28591a2 box17503_12_gram363_run32_eq (box17503_12_gram363_run40_eq)))))

def box17503_12_gram363 : Tree 11 := .close 42 0xa94292a142a1a941a92121a042989276a28591a2725182a021a09276a28575a17251425182a021a0a9805187a28575a154a182a09781a25151a85187a087708387a175a175a8918487a384a1a381a081a371a041
private theorem box17503_12_gram363_checked : box17503_12_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram362_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram363_run (by decide +kernel)

private def box17503_12_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram362_right.bind (run row17503Orientation.signs 5 0x518353a8a381a371a031))).map Grid.toRows)
private def box17503_12_gram364_run0 : Option (Grid 11) := box17503_12_gram364_run0Rows.map Grid.ofRows
private theorem box17503_12_gram364_run0_eq : (box17503_12_gram362_right.bind (run row17503Orientation.signs 5 0x518353a8a381a371a031)) = box17503_12_gram364_run0 := by decide +kernel

private theorem box17503_12_gram364_run : box17503_12_gram362_right.bind (run row17503Orientation.signs 5 0x518353a8a381a371a031) = box17503_12_gram364_run0 :=
  box17503_12_gram364_run0_eq

private def box17503_12_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram364_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram364_left : Option (Grid 11) := box17503_12_gram364_leftRows.map Grid.ofRows
private theorem box17503_12_gram364_left_eq : splitChild? row17503Orientation.signs box17503_12_gram364_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram364_left := by decide +kernel

private def box17503_12_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram364_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram364_right : Option (Grid 11) := box17503_12_gram364_rightRows.map Grid.ofRows
private theorem box17503_12_gram364_right_eq : splitChild? row17503Orientation.signs box17503_12_gram364_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram364_right := by decide +kernel

private def box17503_12_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram364_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081))).map Grid.toRows)
private def box17503_12_gram365_run0 : Option (Grid 11) := box17503_12_gram365_run0Rows.map Grid.ofRows
private theorem box17503_12_gram365_run0_eq : (box17503_12_gram364_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081)) = box17503_12_gram365_run0 := by decide +kernel

private def box17503_12_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram365_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram365_run8 : Option (Grid 11) := box17503_12_gram365_run8Rows.map Grid.ofRows
private theorem box17503_12_gram365_run8_eq : (box17503_12_gram365_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285)) = box17503_12_gram365_run8 := by decide +kernel

private def box17503_12_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram365_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a285))).map Grid.toRows)
private def box17503_12_gram365_run16 : Option (Grid 11) := box17503_12_gram365_run16Rows.map Grid.ofRows
private theorem box17503_12_gram365_run16_eq : (box17503_12_gram365_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a285)) = box17503_12_gram365_run16 := by decide +kernel

private def box17503_12_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram365_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a0))).map Grid.toRows)
private def box17503_12_gram365_run24 : Option (Grid 11) := box17503_12_gram365_run24Rows.map Grid.ofRows
private theorem box17503_12_gram365_run24_eq : (box17503_12_gram365_run16.bind (run row17503Orientation.signs 8 0x729697a192a172a1a941a28591a2a94182a021a0)) = box17503_12_gram365_run24 := by decide +kernel

private def box17503_12_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram365_run24.bind (run row17503Orientation.signs 2 0x729697a1))).map Grid.toRows)
private def box17503_12_gram365_run32 : Option (Grid 11) := box17503_12_gram365_run32Rows.map Grid.ofRows
private theorem box17503_12_gram365_run32_eq : (box17503_12_gram365_run24.bind (run row17503Orientation.signs 2 0x729697a1)) = box17503_12_gram365_run32 := by decide +kernel

private theorem box17503_12_gram365_run : box17503_12_gram364_left.bind (run row17503Orientation.signs 34 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081) = box17503_12_gram365_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081 box17503_12_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a285 box17503_12_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a285 box17503_12_gram365_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x729697a192a172a1a941a28591a2a94182a021a0 box17503_12_gram365_run24_eq (box17503_12_gram365_run32_eq))))

def box17503_12_gram365 : Tree 11 := .close 34 0x729697a192a172a1a941a28591a2a94182a021a09276a28591a272a182a021a09276a28572a182a021a0a28582a0a28582a0a28582a0a25151a8518353a8a98484a1a081
private theorem box17503_12_gram365_checked : box17503_12_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram365_run (by decide +kernel)

private def box17503_12_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram364_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1a25151a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram366_run0 : Option (Grid 11) := box17503_12_gram366_run0Rows.map Grid.ofRows
private theorem box17503_12_gram366_run0_eq : (box17503_12_gram364_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1a25151a8918487a384a140a1a381a081)) = box17503_12_gram366_run0 := by decide +kernel

private def box17503_12_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram366_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1))).map Grid.toRows)
private def box17503_12_gram366_run8 : Option (Grid 11) := box17503_12_gram366_run8Rows.map Grid.ofRows
private theorem box17503_12_gram366_run8_eq : (box17503_12_gram366_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1)) = box17503_12_gram366_run8 := by decide +kernel

private def box17503_12_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram366_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a28572859041))).map Grid.toRows)
private def box17503_12_gram366_run16 : Option (Grid 11) := box17503_12_gram366_run16Rows.map Grid.ofRows
private theorem box17503_12_gram366_run16_eq : (box17503_12_gram366_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a0a98042989276a28572859041)) = box17503_12_gram366_run16 := by decide +kernel

private def box17503_12_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram366_run16.bind (run row17503Orientation.signs 3 0xa94292a142a1))).map Grid.toRows)
private def box17503_12_gram366_run24 : Option (Grid 11) := box17503_12_gram366_run24Rows.map Grid.ofRows
private theorem box17503_12_gram366_run24_eq : (box17503_12_gram366_run16.bind (run row17503Orientation.signs 3 0xa94292a142a1)) = box17503_12_gram366_run24 := by decide +kernel

private theorem box17503_12_gram366_run : box17503_12_gram364_right.bind (run row17503Orientation.signs 27 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1a25151a8918487a384a140a1a381a081) = box17503_12_gram366_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1a25151a8918487a384a140a1a381a081 box17503_12_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1 box17503_12_gram366_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa94292a142a1a92121a0a98042989276a28572859041 box17503_12_gram366_run16_eq (box17503_12_gram366_run24_eq)))

def box17503_12_gram366 : Tree 11 := .close 27 0xa94292a142a1a92121a0a98042989276a2857285904182a042a0a285978182a0a08787a175a1a25151a8918487a384a140a1a381a081
private theorem box17503_12_gram366_checked : box17503_12_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram366_run (by decide +kernel)

def box17503_12_gram364 : Tree 11 := .split 5 0x518353a8a381a371a031 8 10 (-112815980040714) box17503_12_gram365 box17503_12_gram366
private theorem box17503_12_gram364_checked : box17503_12_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram362_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram364_run box17503_12_gram364_left_eq box17503_12_gram364_right_eq box17503_12_gram365_checked box17503_12_gram366_checked

def box17503_12_gram362 : Tree 11 := .split 6 0x5183408153a884a1a3818031 1 10 (63107408756382) box17503_12_gram363 box17503_12_gram364
private theorem box17503_12_gram362_checked : box17503_12_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram361_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram362_run box17503_12_gram362_left_eq box17503_12_gram362_right_eq box17503_12_gram363_checked box17503_12_gram364_checked

private def box17503_12_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram361_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram367_run0 : Option (Grid 11) := box17503_12_gram367_run0Rows.map Grid.ofRows
private theorem box17503_12_gram367_run0_eq : (box17503_12_gram361_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram367_run0 := by decide +kernel

private theorem box17503_12_gram367_run : box17503_12_gram361_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram367_run0 :=
  box17503_12_gram367_run0_eq

private def box17503_12_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram367_run0 0 0 1 10 (63107408756382) false).map Grid.toRows)
private def box17503_12_gram367_left : Option (Grid 11) := box17503_12_gram367_leftRows.map Grid.ofRows
private theorem box17503_12_gram367_left_eq : splitChild? row17503Orientation.signs box17503_12_gram367_run0 0 0 1 10 (63107408756382) false = box17503_12_gram367_left := by decide +kernel

private def box17503_12_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram367_run0 0 0 1 10 (63107408756382) true).map Grid.toRows)
private def box17503_12_gram367_right : Option (Grid 11) := box17503_12_gram367_rightRows.map Grid.ofRows
private theorem box17503_12_gram367_right_eq : splitChild? row17503Orientation.signs box17503_12_gram367_run0 0 0 1 10 (63107408756382) true = box17503_12_gram367_right := by decide +kernel

private def box17503_12_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram367_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_12_gram368_run0 : Option (Grid 11) := box17503_12_gram368_run0Rows.map Grid.ofRows
private theorem box17503_12_gram368_run0_eq : (box17503_12_gram367_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_12_gram368_run0 := by decide +kernel

private theorem box17503_12_gram368_run : box17503_12_gram367_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_12_gram368_run0 :=
  box17503_12_gram368_run0_eq

private def box17503_12_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram368_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram368_left : Option (Grid 11) := box17503_12_gram368_leftRows.map Grid.ofRows
private theorem box17503_12_gram368_left_eq : splitChild? row17503Orientation.signs box17503_12_gram368_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram368_left := by decide +kernel

private def box17503_12_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram368_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram368_right : Option (Grid 11) := box17503_12_gram368_rightRows.map Grid.ofRows
private theorem box17503_12_gram368_right_eq : splitChild? row17503Orientation.signs box17503_12_gram368_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram368_right := by decide +kernel

private def box17503_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram368_left.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_12_gram369_run0 : Option (Grid 11) := box17503_12_gram369_run0Rows.map Grid.ofRows
private theorem box17503_12_gram369_run0_eq : (box17503_12_gram368_left.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_12_gram369_run0 := by decide +kernel

private theorem box17503_12_gram369_run : box17503_12_gram368_left.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_12_gram369_run0 :=
  box17503_12_gram369_run0_eq

private def box17503_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram369_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram369_left : Option (Grid 11) := box17503_12_gram369_leftRows.map Grid.ofRows
private theorem box17503_12_gram369_left_eq : splitChild? row17503Orientation.signs box17503_12_gram369_run0 0 0 1 8 (187740317091245) false = box17503_12_gram369_left := by decide +kernel

private def box17503_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram369_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram369_right : Option (Grid 11) := box17503_12_gram369_rightRows.map Grid.ofRows
private theorem box17503_12_gram369_right_eq : splitChild? row17503Orientation.signs box17503_12_gram369_run0 0 0 1 8 (187740317091245) true = box17503_12_gram369_right := by decide +kernel

private def box17503_12_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram369_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a94151a89184518384a1a0818031))).map Grid.toRows)
private def box17503_12_gram370_run0 : Option (Grid 11) := box17503_12_gram370_run0Rows.map Grid.ofRows
private theorem box17503_12_gram370_run0_eq : (box17503_12_gram369_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a94151a89184518384a1a0818031)) = box17503_12_gram370_run0 := by decide +kernel

private def box17503_12_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram370_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1))).map Grid.toRows)
private def box17503_12_gram370_run8 : Option (Grid 11) := box17503_12_gram370_run8Rows.map Grid.ofRows
private theorem box17503_12_gram370_run8_eq : (box17503_12_gram370_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0927697a175a172a1)) = box17503_12_gram370_run8 := by decide +kernel

private def box17503_12_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram370_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_12_gram370_run16 : Option (Grid 11) := box17503_12_gram370_run16Rows.map Grid.ofRows
private theorem box17503_12_gram370_run16_eq : (box17503_12_gram370_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_12_gram370_run16 := by decide +kernel

private theorem box17503_12_gram370_run : box17503_12_gram369_left.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a94151a89184518384a1a0818031) = box17503_12_gram370_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a94151a89184518384a1a0818031 box17503_12_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a1a251725121a0927697a175a172a1 box17503_12_gram370_run8_eq (box17503_12_gram370_run16_eq))

def box17503_12_gram370 : Tree 11 := .close 21 0x21a7219772969276976292a1a251725121a0927697a175a172a1a251a94151a89184518384a1a0818031
private theorem box17503_12_gram370_checked : box17503_12_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram369_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram370_run (by decide +kernel)

private def box17503_12_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram369_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a89084438190412150512051a850a8918484a140a1a08184318031))).map Grid.toRows)
private def box17503_12_gram371_run0 : Option (Grid 11) := box17503_12_gram371_run0Rows.map Grid.ofRows
private theorem box17503_12_gram371_run0_eq : (box17503_12_gram369_right.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a89084438190412150512051a850a8918484a140a1a08184318031)) = box17503_12_gram371_run0 := by decide +kernel

private def box17503_12_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram371_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a890844381904121505120))).map Grid.toRows)
private def box17503_12_gram371_run8 : Option (Grid 11) := box17503_12_gram371_run8Rows.map Grid.ofRows
private theorem box17503_12_gram371_run8_eq : (box17503_12_gram371_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a890844381904121505120)) = box17503_12_gram371_run8 := by decide +kernel

private def box17503_12_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram371_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a251))).map Grid.toRows)
private def box17503_12_gram371_run16 : Option (Grid 11) := box17503_12_gram371_run16Rows.map Grid.ofRows
private theorem box17503_12_gram371_run16_eq : (box17503_12_gram371_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a0a980908497a175a1a251)) = box17503_12_gram371_run16 := by decide +kernel

private def box17503_12_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram371_run16.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_12_gram371_run24 : Option (Grid 11) := box17503_12_gram371_run24Rows.map Grid.ofRows
private theorem box17503_12_gram371_run24_eq : (box17503_12_gram371_run16.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_12_gram371_run24 := by decide +kernel

private theorem box17503_12_gram371_run : box17503_12_gram369_right.bind (run row17503Orientation.signs 27 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a89084438190412150512051a850a8918484a140a1a08184318031) = box17503_12_gram371_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a89084438190412150512051a850a8918484a140a1a08184318031 box17503_12_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a890844381904121505120 box17503_12_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a251725121a0a980908497a175a1a251 box17503_12_gram371_run16_eq (box17503_12_gram371_run24_eq)))

def box17503_12_gram371 : Tree 11 := .close 27 0xa21021a99276a251725121a0a980908497a175a1a2514031a98051a89084438190412150512051a850a8918484a140a1a08184318031
private theorem box17503_12_gram371_checked : box17503_12_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram369_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram371_run (by decide +kernel)

def box17503_12_gram369 : Tree 11 := .split 2 0x53a8a381 1 8 (187740317091245) box17503_12_gram370 box17503_12_gram371
private theorem box17503_12_gram369_checked : box17503_12_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram368_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram369_run box17503_12_gram369_left_eq box17503_12_gram369_right_eq box17503_12_gram370_checked box17503_12_gram371_checked

private def box17503_12_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram368_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_12_gram372_run0 : Option (Grid 11) := box17503_12_gram372_run0Rows.map Grid.ofRows
private theorem box17503_12_gram372_run0_eq : (box17503_12_gram368_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381)) = box17503_12_gram372_run0 := by decide +kernel

private theorem box17503_12_gram372_run : box17503_12_gram368_right.bind (run row17503Orientation.signs 8 0x87a187a575a1a25151a8518353a8a381) = box17503_12_gram372_run0 :=
  box17503_12_gram372_run0_eq

private def box17503_12_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram372_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram372_left : Option (Grid 11) := box17503_12_gram372_leftRows.map Grid.ofRows
private theorem box17503_12_gram372_left_eq : splitChild? row17503Orientation.signs box17503_12_gram372_run0 0 0 1 8 (187740317091245) false = box17503_12_gram372_left := by decide +kernel

private def box17503_12_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram372_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram372_right : Option (Grid 11) := box17503_12_gram372_rightRows.map Grid.ofRows
private theorem box17503_12_gram372_right_eq : splitChild? row17503Orientation.signs box17503_12_gram372_run0 0 0 1 8 (187740317091245) true = box17503_12_gram372_right := by decide +kernel

private def box17503_12_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram372_left.bind (run row17503Orientation.signs 8 0x512021a99276a285a9819781725182a021a051a850a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_12_gram373_run0 : Option (Grid 11) := box17503_12_gram373_run0Rows.map Grid.ofRows
private theorem box17503_12_gram373_run0_eq : (box17503_12_gram372_left.bind (run row17503Orientation.signs 8 0x512021a99276a285a9819781725182a021a051a850a8918487a184a1a0818031)) = box17503_12_gram373_run0 := by decide +kernel

private def box17503_12_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram373_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a9819781725182a0))).map Grid.toRows)
private def box17503_12_gram373_run8 : Option (Grid 11) := box17503_12_gram373_run8Rows.map Grid.ofRows
private theorem box17503_12_gram373_run8_eq : (box17503_12_gram373_run0.bind (run row17503Orientation.signs 8 0x512021a99276a285a9819781725182a0)) = box17503_12_gram373_run8 := by decide +kernel

private theorem box17503_12_gram373_run : box17503_12_gram372_left.bind (run row17503Orientation.signs 16 0x512021a99276a285a9819781725182a021a051a850a8918487a184a1a0818031) = box17503_12_gram373_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a99276a285a9819781725182a021a051a850a8918487a184a1a0818031 box17503_12_gram373_run0_eq (box17503_12_gram373_run8_eq)

def box17503_12_gram373 : Tree 11 := .close 16 0x512021a99276a285a9819781725182a021a051a850a8918487a184a1a0818031
private theorem box17503_12_gram373_checked : box17503_12_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram373_run (by decide +kernel)

private def box17503_12_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram372_right.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a942989276938497a192a197814381a2517251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram374_run0 : Option (Grid 11) := box17503_12_gram374_run0Rows.map Grid.ofRows
private theorem box17503_12_gram374_run0_eq : (box17503_12_gram372_right.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a942989276938497a192a197814381a2517251a94121a051a8918484a1a0818031)) = box17503_12_gram374_run0 := by decide +kernel

private def box17503_12_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram374_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a942989276938497a192a197814381a251))).map Grid.toRows)
private def box17503_12_gram374_run8 : Option (Grid 11) := box17503_12_gram374_run8Rows.map Grid.ofRows
private theorem box17503_12_gram374_run8_eq : (box17503_12_gram374_run0.bind (run row17503Orientation.signs 8 0x934242a1a25142a021a0321021a942989276938497a192a197814381a251)) = box17503_12_gram374_run8 := by decide +kernel

private def box17503_12_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram374_run8.bind (run row17503Orientation.signs 7 0x934242a1a25142a021a0321021a9))).map Grid.toRows)
private def box17503_12_gram374_run16 : Option (Grid 11) := box17503_12_gram374_run16Rows.map Grid.ofRows
private theorem box17503_12_gram374_run16_eq : (box17503_12_gram374_run8.bind (run row17503Orientation.signs 7 0x934242a1a25142a021a0321021a9)) = box17503_12_gram374_run16 := by decide +kernel

private theorem box17503_12_gram374_run : box17503_12_gram372_right.bind (run row17503Orientation.signs 23 0x934242a1a25142a021a0321021a942989276938497a192a197814381a2517251a94121a051a8918484a1a0818031) = box17503_12_gram374_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x934242a1a25142a021a0321021a942989276938497a192a197814381a2517251a94121a051a8918484a1a0818031 box17503_12_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x934242a1a25142a021a0321021a942989276938497a192a197814381a251 box17503_12_gram374_run8_eq (box17503_12_gram374_run16_eq))

def box17503_12_gram374 : Tree 11 := .close 23 0x934242a1a25142a021a0321021a942989276938497a192a197814381a2517251a94121a051a8918484a1a0818031
private theorem box17503_12_gram374_checked : box17503_12_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram372_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram374_run (by decide +kernel)

def box17503_12_gram372 : Tree 11 := .split 8 0x87a187a575a1a25151a8518353a8a381 1 8 (187740317091245) box17503_12_gram373 box17503_12_gram374
private theorem box17503_12_gram372_checked : box17503_12_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram372_run box17503_12_gram372_left_eq box17503_12_gram372_right_eq box17503_12_gram373_checked box17503_12_gram374_checked

def box17503_12_gram368 : Tree 11 := .split 3 0xa04140314381 8 10 (-112815980040714) box17503_12_gram369 box17503_12_gram372
private theorem box17503_12_gram368_checked : box17503_12_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram368_run box17503_12_gram368_left_eq box17503_12_gram368_right_eq box17503_12_gram369_checked box17503_12_gram372_checked

private theorem box17503_12_gram375_run : box17503_12_gram367_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram367_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram367_right

private def box17503_12_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram367_right 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram375_left : Option (Grid 11) := box17503_12_gram375_leftRows.map Grid.ofRows
private theorem box17503_12_gram375_left_eq : splitChild? row17503Orientation.signs box17503_12_gram367_right 0 0 8 10 (-112815980040714) false = box17503_12_gram375_left := by decide +kernel

private def box17503_12_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram367_right 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram375_right : Option (Grid 11) := box17503_12_gram375_rightRows.map Grid.ofRows
private theorem box17503_12_gram375_right_eq : splitChild? row17503Orientation.signs box17503_12_gram367_right 0 0 8 10 (-112815980040714) true = box17503_12_gram375_right := by decide +kernel

private def box17503_12_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram375_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1))).map Grid.toRows)
private def box17503_12_gram376_run0 : Option (Grid 11) := box17503_12_gram376_run0Rows.map Grid.ofRows
private theorem box17503_12_gram376_run0_eq : (box17503_12_gram375_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1)) = box17503_12_gram376_run0 := by decide +kernel

private theorem box17503_12_gram376_run : box17503_12_gram375_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1) = box17503_12_gram376_run0 :=
  box17503_12_gram376_run0_eq

private def box17503_12_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram376_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram376_left : Option (Grid 11) := box17503_12_gram376_leftRows.map Grid.ofRows
private theorem box17503_12_gram376_left_eq : splitChild? row17503Orientation.signs box17503_12_gram376_run0 0 0 1 8 (187740317091245) false = box17503_12_gram376_left := by decide +kernel

private def box17503_12_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram376_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram376_right : Option (Grid 11) := box17503_12_gram376_rightRows.map Grid.ofRows
private theorem box17503_12_gram376_right_eq : splitChild? row17503Orientation.signs box17503_12_gram376_run0 0 0 1 8 (187740317091245) true = box17503_12_gram376_right := by decide +kernel

private def box17503_12_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram376_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a9419041512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram377_run0 : Option (Grid 11) := box17503_12_gram377_run0Rows.map Grid.ofRows
private theorem box17503_12_gram377_run0_eq : (box17503_12_gram376_left.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a9419041512050a8918484a140a1a0818031)) = box17503_12_gram377_run0 := by decide +kernel

private def box17503_12_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram377_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a941))).map Grid.toRows)
private def box17503_12_gram377_run8 : Option (Grid 11) := box17503_12_gram377_run8Rows.map Grid.ofRows
private theorem box17503_12_gram377_run8_eq : (box17503_12_gram377_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a941)) = box17503_12_gram377_run8 := by decide +kernel

private def box17503_12_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram377_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a2517251))).map Grid.toRows)
private def box17503_12_gram377_run16 : Option (Grid 11) := box17503_12_gram377_run16Rows.map Grid.ofRows
private theorem box17503_12_gram377_run16_eq : (box17503_12_gram377_run8.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a9927697a1a2517251)) = box17503_12_gram377_run16 := by decide +kernel

private def box17503_12_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram377_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_12_gram377_run24 : Option (Grid 11) := box17503_12_gram377_run24Rows.map Grid.ofRows
private theorem box17503_12_gram377_run24_eq : (box17503_12_gram377_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_12_gram377_run24 := by decide +kernel

private theorem box17503_12_gram377_run : box17503_12_gram376_left.bind (run row17503Orientation.signs 25 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a9419041512050a8918484a140a1a0818031) = box17503_12_gram377_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a9419041512050a8918484a140a1a0818031 box17503_12_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a941 box17503_12_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a05120a21021a9927697a1a2517251 box17503_12_gram377_run16_eq (box17503_12_gram377_run24_eq)))

def box17503_12_gram377 : Tree 11 := .close 25 0xa25121a05120a21021a9927697a1a251725121a0a98075a1a25151a8908490a1a9419041512050a8918484a140a1a0818031
private theorem box17503_12_gram377_checked : box17503_12_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram377_run (by decide +kernel)

private def box17503_12_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram376_right.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a0419041403153a891a884a14381a081408184318031))).map Grid.toRows)
private def box17503_12_gram378_run0 : Option (Grid 11) := box17503_12_gram378_run0Rows.map Grid.ofRows
private theorem box17503_12_gram378_run0_eq : (box17503_12_gram376_right.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a0419041403153a891a884a14381a081408184318031)) = box17503_12_gram378_run0 := by decide +kernel

private def box17503_12_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram378_run0.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a04190414031))).map Grid.toRows)
private def box17503_12_gram378_run8 : Option (Grid 11) := box17503_12_gram378_run8Rows.map Grid.ofRows
private theorem box17503_12_gram378_run8_eq : (box17503_12_gram378_run0.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a04190414031)) = box17503_12_gram378_run8 := by decide +kernel

private def box17503_12_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram378_run8.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a8))).map Grid.toRows)
private def box17503_12_gram378_run16 : Option (Grid 11) := box17503_12_gram378_run16Rows.map Grid.ofRows
private theorem box17503_12_gram378_run16_eq : (box17503_12_gram378_run8.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a8)) = box17503_12_gram378_run16 := by decide +kernel

private def box17503_12_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram378_run16.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a1))).map Grid.toRows)
private def box17503_12_gram378_run24 : Option (Grid 11) := box17503_12_gram378_run24Rows.map Grid.ofRows
private theorem box17503_12_gram378_run24_eq : (box17503_12_gram378_run16.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a1)) = box17503_12_gram378_run24 := by decide +kernel

private def box17503_12_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram378_run24.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a2103210))).map Grid.toRows)
private def box17503_12_gram378_run32 : Option (Grid 11) := box17503_12_gram378_run32Rows.map Grid.ofRows
private theorem box17503_12_gram378_run32_eq : (box17503_12_gram378_run24.bind (run row17503Orientation.signs 8 0x50929582905292a18231502121a0a2103210)) = box17503_12_gram378_run32 := by decide +kernel

private def box17503_12_gram378_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram378_run32.bind (run row17503Orientation.signs 1 0x5092))).map Grid.toRows)
private def box17503_12_gram378_run40 : Option (Grid 11) := box17503_12_gram378_run40Rows.map Grid.ofRows
private theorem box17503_12_gram378_run40_eq : (box17503_12_gram378_run32.bind (run row17503Orientation.signs 1 0x5092)) = box17503_12_gram378_run40 := by decide +kernel

private theorem box17503_12_gram378_run : box17503_12_gram376_right.bind (run row17503Orientation.signs 41 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a0419041403153a891a884a14381a081408184318031) = box17503_12_gram378_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a0419041403153a891a884a14381a081408184318031 box17503_12_gram378_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a04190414031 box17503_12_gram378_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a8 box17503_12_gram378_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a1 box17503_12_gram378_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x50929582905292a18231502121a0a2103210 box17503_12_gram378_run32_eq (box17503_12_gram378_run40_eq)))))

def box17503_12_gram378 : Tree 11 := .close 41 0x50929582905292a18231502121a0a210321021a9927682a5a251725121a0954375a154a1a25121a051a8a0414031512050a89384908497a14381a941a0419041403153a891a884a14381a081408184318031
private theorem box17503_12_gram378_checked : box17503_12_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram376_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram378_run (by decide +kernel)

def box17503_12_gram376 : Tree 11 := .split 5 0xa04140314381a28584a1 1 8 (187740317091245) box17503_12_gram377 box17503_12_gram378
private theorem box17503_12_gram376_checked : box17503_12_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram375_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram376_run box17503_12_gram376_left_eq box17503_12_gram376_right_eq box17503_12_gram377_checked box17503_12_gram378_checked

private def box17503_12_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram375_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_12_gram379_run0 : Option (Grid 11) := box17503_12_gram379_run0Rows.map Grid.ofRows
private theorem box17503_12_gram379_run0_eq : (box17503_12_gram375_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_12_gram379_run0 := by decide +kernel

private theorem box17503_12_gram379_run : box17503_12_gram375_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_12_gram379_run0 :=
  box17503_12_gram379_run0_eq

private def box17503_12_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram379_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram379_left : Option (Grid 11) := box17503_12_gram379_leftRows.map Grid.ofRows
private theorem box17503_12_gram379_left_eq : splitChild? row17503Orientation.signs box17503_12_gram379_run0 0 0 1 8 (187740317091245) false = box17503_12_gram379_left := by decide +kernel

private def box17503_12_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram379_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram379_right : Option (Grid 11) := box17503_12_gram379_rightRows.map Grid.ofRows
private theorem box17503_12_gram379_right_eq : splitChild? row17503Orientation.signs box17503_12_gram379_run0 0 0 1 8 (187740317091245) true = box17503_12_gram379_right := by decide +kernel

private def box17503_12_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram379_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251903151a893849184518384a1a0818031))).map Grid.toRows)
private def box17503_12_gram380_run0 : Option (Grid 11) := box17503_12_gram380_run0Rows.map Grid.ofRows
private theorem box17503_12_gram380_run0_eq : (box17503_12_gram379_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251903151a893849184518384a1a0818031)) = box17503_12_gram380_run0 := by decide +kernel

private def box17503_12_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram380_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251))).map Grid.toRows)
private def box17503_12_gram380_run8 : Option (Grid 11) := box17503_12_gram380_run8Rows.map Grid.ofRows
private theorem box17503_12_gram380_run8_eq : (box17503_12_gram380_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251)) = box17503_12_gram380_run8 := by decide +kernel

private def box17503_12_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram380_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28597a1725182a0))).map Grid.toRows)
private def box17503_12_gram380_run16 : Option (Grid 11) := box17503_12_gram380_run16Rows.map Grid.ofRows
private theorem box17503_12_gram380_run16_eq : (box17503_12_gram380_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28597a1725182a0)) = box17503_12_gram380_run16 := by decide +kernel

private theorem box17503_12_gram380_run : box17503_12_gram379_left.bind (run row17503Orientation.signs 23 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251903151a893849184518384a1a0818031) = box17503_12_gram380_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251903151a893849184518384a1a0818031 box17503_12_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251 box17503_12_gram380_run8_eq (box17503_12_gram380_run16_eq))

def box17503_12_gram380 : Tree 11 := .close 23 0xa21021a99276a28597a1725182a021a0a980908475a190a1a9814081a251903151a893849184518384a1a0818031
private theorem box17503_12_gram380_checked : box17503_12_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram379_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram380_run (by decide +kernel)

private def box17503_12_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram379_right.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150512091a851a850a884a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram381_run0 : Option (Grid 11) := box17503_12_gram381_run0Rows.map Grid.ofRows
private theorem box17503_12_gram381_run0_eq : (box17503_12_gram379_right.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150512091a851a850a884a140a1a0818031)) = box17503_12_gram381_run0 := by decide +kernel

private def box17503_12_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram381_run0.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150))).map Grid.toRows)
private def box17503_12_gram381_run8 : Option (Grid 11) := box17503_12_gram381_run8Rows.map Grid.ofRows
private theorem box17503_12_gram381_run8_eq : (box17503_12_gram381_run0.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150)) = box17503_12_gram381_run8 := by decide +kernel

private def box17503_12_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram381_run8.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a1))).map Grid.toRows)
private def box17503_12_gram381_run16 : Option (Grid 11) := box17503_12_gram381_run16Rows.map Grid.ofRows
private theorem box17503_12_gram381_run16_eq : (box17503_12_gram381_run8.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a1)) = box17503_12_gram381_run16 := by decide +kernel

private def box17503_12_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram381_run16.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a032109276))).map Grid.toRows)
private def box17503_12_gram381_run24 : Option (Grid 11) := box17503_12_gram381_run24Rows.map Grid.ofRows
private theorem box17503_12_gram381_run24_eq : (box17503_12_gram381_run16.bind (run row17503Orientation.signs 8 0x312021a992763294924342a1a2517251425121a032109276)) = box17503_12_gram381_run24 := by decide +kernel

private def box17503_12_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram381_run24.bind (run row17503Orientation.signs 4 0x312021a992763294))).map Grid.toRows)
private def box17503_12_gram381_run32 : Option (Grid 11) := box17503_12_gram381_run32Rows.map Grid.ofRows
private theorem box17503_12_gram381_run32_eq : (box17503_12_gram381_run24.bind (run row17503Orientation.signs 4 0x312021a992763294)) = box17503_12_gram381_run32 := by decide +kernel

private theorem box17503_12_gram381_run : box17503_12_gram379_right.bind (run row17503Orientation.signs 36 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150512091a851a850a884a140a1a0818031) = box17503_12_gram381_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150512091a851a850a884a140a1a0818031 box17503_12_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150 box17503_12_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a1 box17503_12_gram381_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a992763294924342a1a2517251425121a032109276 box17503_12_gram381_run24_eq (box17503_12_gram381_run32_eq))))

def box17503_12_gram381 : Tree 11 := .close 36 0x312021a992763294924342a1a2517251425121a03210927697a192a1a251725121a0a980908475a154a1a251403151a89384438190412150512091a851a850a884a140a1a0818031
private theorem box17503_12_gram381_checked : box17503_12_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram379_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram381_run (by decide +kernel)

def box17503_12_gram379 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (187740317091245) box17503_12_gram380 box17503_12_gram381
private theorem box17503_12_gram379_checked : box17503_12_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram379_run box17503_12_gram379_left_eq box17503_12_gram379_right_eq box17503_12_gram380_checked box17503_12_gram381_checked

def box17503_12_gram375 : Tree 11 := .split 0 0x0 8 10 (-112815980040714) box17503_12_gram376 box17503_12_gram379
private theorem box17503_12_gram375_checked : box17503_12_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram375_run box17503_12_gram375_left_eq box17503_12_gram375_right_eq box17503_12_gram376_checked box17503_12_gram379_checked

def box17503_12_gram367 : Tree 11 := .split 1 0x8431 1 10 (63107408756382) box17503_12_gram368 box17503_12_gram375
private theorem box17503_12_gram367_checked : box17503_12_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram361_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram367_run box17503_12_gram367_left_eq box17503_12_gram367_right_eq box17503_12_gram368_checked box17503_12_gram375_checked

def box17503_12_gram361 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram362 box17503_12_gram367
private theorem box17503_12_gram361_checked : box17503_12_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram331_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram361_run box17503_12_gram361_left_eq box17503_12_gram361_right_eq box17503_12_gram362_checked box17503_12_gram367_checked

def box17503_12_gram331 : Tree 11 := .split 0 0x0 8 10 (-125243122861796) box17503_12_gram332 box17503_12_gram361
theorem box17503_12_gram331_checked : box17503_12_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram330_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram331_run box17503_12_gram331_left_eq box17503_12_gram331_right_eq box17503_12_gram332_checked box17503_12_gram361_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
