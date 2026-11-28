module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram353_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram354_run0 : Option (Grid 11) := box17503_14_gram354_run0Rows.map Grid.ofRows
private theorem box17503_14_gram354_run0_eq : (box17503_14_gram353_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram354_run0 := by decide +kernel

private theorem box17503_14_gram354_run : box17503_14_gram353_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram354_run0 :=
  box17503_14_gram354_run0_eq

private def box17503_14_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram354_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram354_left : Option (Grid 11) := box17503_14_gram354_leftRows.map Grid.ofRows
private theorem box17503_14_gram354_left_eq : splitChild? row17503Orientation.signs box17503_14_gram354_run0 0 0 1 8 (176708850399454) false = box17503_14_gram354_left := by decide +kernel

private def box17503_14_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram354_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram354_right : Option (Grid 11) := box17503_14_gram354_rightRows.map Grid.ofRows
private theorem box17503_14_gram354_right_eq : splitChild? row17503Orientation.signs box17503_14_gram354_run0 0 0 1 8 (176708850399454) true = box17503_14_gram354_right := by decide +kernel

private def box17503_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram354_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_14_gram355_run0 : Option (Grid 11) := box17503_14_gram355_run0Rows.map Grid.ofRows
private theorem box17503_14_gram355_run0_eq : (box17503_14_gram354_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_14_gram355_run0 := by decide +kernel

private theorem box17503_14_gram355_run : box17503_14_gram354_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_14_gram355_run0 :=
  box17503_14_gram355_run0_eq

private def box17503_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram355_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram355_left : Option (Grid 11) := box17503_14_gram355_leftRows.map Grid.ofRows
private theorem box17503_14_gram355_left_eq : splitChild? row17503Orientation.signs box17503_14_gram355_run0 0 0 1 10 (65054350993799) false = box17503_14_gram355_left := by decide +kernel

private def box17503_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram355_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram355_right : Option (Grid 11) := box17503_14_gram355_rightRows.map Grid.ofRows
private theorem box17503_14_gram355_right_eq : splitChild? row17503Orientation.signs box17503_14_gram355_run0 0 0 1 10 (65054350993799) true = box17503_14_gram355_right := by decide +kernel

private def box17503_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram355_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram356_run0 : Option (Grid 11) := box17503_14_gram356_run0Rows.map Grid.ofRows
private theorem box17503_14_gram356_run0_eq : (box17503_14_gram355_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram356_run0 := by decide +kernel

private theorem box17503_14_gram356_run : box17503_14_gram355_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram356_run0 :=
  box17503_14_gram356_run0_eq

private def box17503_14_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram356_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram356_left : Option (Grid 11) := box17503_14_gram356_leftRows.map Grid.ofRows
private theorem box17503_14_gram356_left_eq : splitChild? row17503Orientation.signs box17503_14_gram356_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram356_left := by decide +kernel

private def box17503_14_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram356_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram356_right : Option (Grid 11) := box17503_14_gram356_rightRows.map Grid.ofRows
private theorem box17503_14_gram356_right_eq : splitChild? row17503Orientation.signs box17503_14_gram356_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram356_right := by decide +kernel

private def box17503_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram356_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081))).map Grid.toRows)
private def box17503_14_gram357_run0 : Option (Grid 11) := box17503_14_gram357_run0Rows.map Grid.ofRows
private theorem box17503_14_gram357_run0_eq : (box17503_14_gram356_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081)) = box17503_14_gram357_run0 := by decide +kernel

private theorem box17503_14_gram357_run : box17503_14_gram356_left.bind (run row17503Orientation.signs 8 0x90839381512050a8a285918484a1a081) = box17503_14_gram357_run0 :=
  box17503_14_gram357_run0_eq

private def box17503_14_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram357_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram357_left : Option (Grid 11) := box17503_14_gram357_leftRows.map Grid.ofRows
private theorem box17503_14_gram357_left_eq : splitChild? row17503Orientation.signs box17503_14_gram357_run0 0 0 1 8 (164730420639040) false = box17503_14_gram357_left := by decide +kernel

private def box17503_14_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram357_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram357_right : Option (Grid 11) := box17503_14_gram357_rightRows.map Grid.ofRows
private theorem box17503_14_gram357_right_eq : splitChild? row17503Orientation.signs box17503_14_gram357_run0 0 0 1 8 (164730420639040) true = box17503_14_gram357_right := by decide +kernel

private def box17503_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram357_left.bind (run row17503Orientation.signs 8 0x8051512021a9927650a297a172a1a25121a0a98051a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram358_run0 : Option (Grid 11) := box17503_14_gram358_run0Rows.map Grid.ofRows
private theorem box17503_14_gram358_run0_eq : (box17503_14_gram357_left.bind (run row17503Orientation.signs 8 0x8051512021a9927650a297a172a1a25121a0a98051a850a89184908484a190a140a1a981a0818031)) = box17503_14_gram358_run0 := by decide +kernel

private def box17503_14_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram358_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927650a297a172a1a25121a0a98051a850a8))).map Grid.toRows)
private def box17503_14_gram358_run8 : Option (Grid 11) := box17503_14_gram358_run8Rows.map Grid.ofRows
private theorem box17503_14_gram358_run8_eq : (box17503_14_gram358_run0.bind (run row17503Orientation.signs 8 0x8051512021a9927650a297a172a1a25121a0a98051a850a8)) = box17503_14_gram358_run8 := by decide +kernel

private def box17503_14_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram358_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276))).map Grid.toRows)
private def box17503_14_gram358_run16 : Option (Grid 11) := box17503_14_gram358_run16Rows.map Grid.ofRows
private theorem box17503_14_gram358_run16_eq : (box17503_14_gram358_run8.bind (run row17503Orientation.signs 4 0x8051512021a99276)) = box17503_14_gram358_run16 := by decide +kernel

private theorem box17503_14_gram358_run : box17503_14_gram357_left.bind (run row17503Orientation.signs 20 0x8051512021a9927650a297a172a1a25121a0a98051a850a89184908484a190a140a1a981a0818031) = box17503_14_gram358_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8051512021a9927650a297a172a1a25121a0a98051a850a89184908484a190a140a1a981a0818031 box17503_14_gram358_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8051512021a9927650a297a172a1a25121a0a98051a850a8 box17503_14_gram358_run8_eq (box17503_14_gram358_run16_eq))

def box17503_14_gram358 : Tree 11 := .close 20 0x8051512021a9927650a297a172a1a25121a0a98051a850a89184908484a190a140a1a981a0818031
private theorem box17503_14_gram358_checked : box17503_14_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram357_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram358_run (by decide +kernel)

private def box17503_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram357_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram359_run0 : Option (Grid 11) := box17503_14_gram359_run0Rows.map Grid.ofRows
private theorem box17503_14_gram359_run0_eq : (box17503_14_gram357_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031)) = box17503_14_gram359_run0 := by decide +kernel

private def box17503_14_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0))).map Grid.toRows)
private def box17503_14_gram359_run8 : Option (Grid 11) := box17503_14_gram359_run8Rows.map Grid.ofRows
private theorem box17503_14_gram359_run8_eq : (box17503_14_gram359_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0)) = box17503_14_gram359_run8 := by decide +kernel

private def box17503_14_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram359_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1))).map Grid.toRows)
private def box17503_14_gram359_run16 : Option (Grid 11) := box17503_14_gram359_run16Rows.map Grid.ofRows
private theorem box17503_14_gram359_run16_eq : (box17503_14_gram359_run8.bind (run row17503Orientation.signs 4 0xa21021a9927697a1)) = box17503_14_gram359_run16 := by decide +kernel

private theorem box17503_14_gram359_run : box17503_14_gram357_right.bind (run row17503Orientation.signs 20 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031) = box17503_14_gram359_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031 box17503_14_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0 box17503_14_gram359_run8_eq (box17503_14_gram359_run16_eq))

def box17503_14_gram359 : Tree 11 := .close 20 0xa21021a9927697a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031
private theorem box17503_14_gram359_checked : box17503_14_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram357_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram359_run (by decide +kernel)

def box17503_14_gram357 : Tree 11 := .split 8 0x90839381512050a8a285918484a1a081 1 8 (164730420639040) box17503_14_gram358 box17503_14_gram359
private theorem box17503_14_gram357_checked : box17503_14_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram356_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram357_run box17503_14_gram357_left_eq box17503_14_gram357_right_eq box17503_14_gram358_checked box17503_14_gram359_checked

private def box17503_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram356_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_14_gram360_run0 : Option (Grid 11) := box17503_14_gram360_run0Rows.map Grid.ofRows
private theorem box17503_14_gram360_run0_eq : (box17503_14_gram356_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381)) = box17503_14_gram360_run0 := by decide +kernel

private theorem box17503_14_gram360_run : box17503_14_gram356_right.bind (run row17503Orientation.signs 8 0x87a582a575a1a25151a8518353a8a381) = box17503_14_gram360_run0 :=
  box17503_14_gram360_run0_eq

private def box17503_14_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram360_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram360_left : Option (Grid 11) := box17503_14_gram360_leftRows.map Grid.ofRows
private theorem box17503_14_gram360_left_eq : splitChild? row17503Orientation.signs box17503_14_gram360_run0 0 0 1 8 (164730420639040) false = box17503_14_gram360_left := by decide +kernel

private def box17503_14_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram360_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram360_right : Option (Grid 11) := box17503_14_gram360_rightRows.map Grid.ofRows
private theorem box17503_14_gram360_right_eq : splitChild? row17503Orientation.signs box17503_14_gram360_run0 0 0 1 8 (164730420639040) true = box17503_14_gram360_right := by decide +kernel

private def box17503_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram360_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a051a8a984918487a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram361_run0 : Option (Grid 11) := box17503_14_gram361_run0Rows.map Grid.ofRows
private theorem box17503_14_gram361_run0_eq : (box17503_14_gram360_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a051a8a984918487a184a1a0818031)) = box17503_14_gram361_run0 := by decide +kernel

private def box17503_14_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram361_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a19781a25182a0))).map Grid.toRows)
private def box17503_14_gram361_run8 : Option (Grid 11) := box17503_14_gram361_run8Rows.map Grid.ofRows
private theorem box17503_14_gram361_run8_eq : (box17503_14_gram361_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a19781a25182a0)) = box17503_14_gram361_run8 := by decide +kernel

private theorem box17503_14_gram361_run : box17503_14_gram360_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a19781a25182a021a051a8a984918487a184a1a0818031) = box17503_14_gram361_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a19781a25182a021a051a8a984918487a184a1a0818031 box17503_14_gram361_run0_eq (box17503_14_gram361_run8_eq)

def box17503_14_gram361 : Tree 11 := .close 15 0x21a77296a28592a19781a25182a021a051a8a984918487a184a1a0818031
private theorem box17503_14_gram361_checked : box17503_14_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram361_run (by decide +kernel)

private def box17503_14_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram360_right.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a021a051a850a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram362_run0 : Option (Grid 11) := box17503_14_gram362_run0Rows.map Grid.ofRows
private theorem box17503_14_gram362_run0_eq : (box17503_14_gram360_right.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a021a051a850a8918484a140a1a0818031)) = box17503_14_gram362_run0 := by decide +kernel

private def box17503_14_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram362_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a0))).map Grid.toRows)
private def box17503_14_gram362_run8 : Option (Grid 11) := box17503_14_gram362_run8Rows.map Grid.ofRows
private theorem box17503_14_gram362_run8_eq : (box17503_14_gram362_run0.bind (run row17503Orientation.signs 8 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a0)) = box17503_14_gram362_run8 := by decide +kernel

private def box17503_14_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram362_run8.bind (run row17503Orientation.signs 7 0x542121a0512021a942989276a285))).map Grid.toRows)
private def box17503_14_gram362_run16 : Option (Grid 11) := box17503_14_gram362_run16Rows.map Grid.ofRows
private theorem box17503_14_gram362_run16_eq : (box17503_14_gram362_run8.bind (run row17503Orientation.signs 7 0x542121a0512021a942989276a285)) = box17503_14_gram362_run16 := by decide +kernel

private theorem box17503_14_gram362_run : box17503_14_gram360_right.bind (run row17503Orientation.signs 23 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a021a051a850a8918484a140a1a0818031) = box17503_14_gram362_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a021a051a850a8918484a140a1a0818031 box17503_14_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a0 box17503_14_gram362_run8_eq (box17503_14_gram362_run16_eq))

def box17503_14_gram362 : Tree 11 := .close 23 0x542121a0512021a942989276a28597a154a192a1a2517251a94182a042a021a051a850a8918484a140a1a0818031
private theorem box17503_14_gram362_checked : box17503_14_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram362_run (by decide +kernel)

def box17503_14_gram360 : Tree 11 := .split 8 0x87a582a575a1a25151a8518353a8a381 1 8 (164730420639040) box17503_14_gram361 box17503_14_gram362
private theorem box17503_14_gram360_checked : box17503_14_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram356_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram360_run box17503_14_gram360_left_eq box17503_14_gram360_right_eq box17503_14_gram361_checked box17503_14_gram362_checked

def box17503_14_gram356 : Tree 11 := .split 1 0xa041 8 10 (-139024183135517) box17503_14_gram357 box17503_14_gram360
private theorem box17503_14_gram356_checked : box17503_14_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram355_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram356_run box17503_14_gram356_left_eq box17503_14_gram356_right_eq box17503_14_gram357_checked box17503_14_gram360_checked

private def box17503_14_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram355_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram363_run0 : Option (Grid 11) := box17503_14_gram363_run0Rows.map Grid.ofRows
private theorem box17503_14_gram363_run0_eq : (box17503_14_gram355_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram363_run0 := by decide +kernel

private theorem box17503_14_gram363_run : box17503_14_gram355_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_14_gram363_run0 :=
  box17503_14_gram363_run0_eq

private def box17503_14_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram363_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram363_left : Option (Grid 11) := box17503_14_gram363_leftRows.map Grid.ofRows
private theorem box17503_14_gram363_left_eq : splitChild? row17503Orientation.signs box17503_14_gram363_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram363_left := by decide +kernel

private def box17503_14_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram363_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram363_right : Option (Grid 11) := box17503_14_gram363_rightRows.map Grid.ofRows
private theorem box17503_14_gram363_right_eq : splitChild? row17503Orientation.signs box17503_14_gram363_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram363_right := by decide +kernel

private def box17503_14_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram363_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285))).map Grid.toRows)
private def box17503_14_gram364_run0 : Option (Grid 11) := box17503_14_gram364_run0Rows.map Grid.ofRows
private theorem box17503_14_gram364_run0_eq : (box17503_14_gram363_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285)) = box17503_14_gram364_run0 := by decide +kernel

private theorem box17503_14_gram364_run : box17503_14_gram363_left.bind (run row17503Orientation.signs 4 0x9083938191a8a285) = box17503_14_gram364_run0 :=
  box17503_14_gram364_run0_eq

private def box17503_14_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram364_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram364_left : Option (Grid 11) := box17503_14_gram364_leftRows.map Grid.ofRows
private theorem box17503_14_gram364_left_eq : splitChild? row17503Orientation.signs box17503_14_gram364_run0 0 0 1 8 (164730420639040) false = box17503_14_gram364_left := by decide +kernel

private def box17503_14_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram364_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram364_right : Option (Grid 11) := box17503_14_gram364_rightRows.map Grid.ofRows
private theorem box17503_14_gram364_right_eq : splitChild? row17503Orientation.signs box17503_14_gram364_run0 0 0 1 8 (164730420639040) true = box17503_14_gram364_right := by decide +kernel

private def box17503_14_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram364_left.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram365_run0 : Option (Grid 11) := box17503_14_gram365_run0Rows.map Grid.ofRows
private theorem box17503_14_gram365_run0_eq : (box17503_14_gram364_left.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031)) = box17503_14_gram365_run0 := by decide +kernel

private def box17503_14_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram365_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a8a285908182a0))).map Grid.toRows)
private def box17503_14_gram365_run8 : Option (Grid 11) := box17503_14_gram365_run8Rows.map Grid.ofRows
private theorem box17503_14_gram365_run8_eq : (box17503_14_gram365_run0.bind (run row17503Orientation.signs 8 0x7296927697a192a172a1a25121a0a98051a8a285908182a0)) = box17503_14_gram365_run8 := by decide +kernel

private def box17503_14_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram365_run8.bind (run row17503Orientation.signs 4 0x7296927697a192a1))).map Grid.toRows)
private def box17503_14_gram365_run16 : Option (Grid 11) := box17503_14_gram365_run16Rows.map Grid.ofRows
private theorem box17503_14_gram365_run16_eq : (box17503_14_gram365_run8.bind (run row17503Orientation.signs 4 0x7296927697a192a1)) = box17503_14_gram365_run16 := by decide +kernel

private theorem box17503_14_gram365_run : box17503_14_gram364_left.bind (run row17503Orientation.signs 20 0x7296927697a192a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031) = box17503_14_gram365_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x7296927697a192a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031 box17503_14_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x7296927697a192a172a1a25121a0a98051a8a285908182a0 box17503_14_gram365_run8_eq (box17503_14_gram365_run16_eq))

def box17503_14_gram365 : Tree 11 := .close 20 0x7296927697a192a172a1a25121a0a98051a8a285908182a0512050a8918484a190a1a981a0818031
private theorem box17503_14_gram365_checked : box17503_14_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram365_run (by decide +kernel)

private def box17503_14_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram364_right.bind (run row17503Orientation.signs 8 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a8908121a0512091a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram366_run0 : Option (Grid 11) := box17503_14_gram366_run0Rows.map Grid.ofRows
private theorem box17503_14_gram366_run0_eq : (box17503_14_gram364_right.bind (run row17503Orientation.signs 8 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a8908121a0512091a850a890a1a981a0818031)) = box17503_14_gram366_run0 := by decide +kernel

private def box17503_14_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram366_run0.bind (run row17503Orientation.signs 8 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a89081))).map Grid.toRows)
private def box17503_14_gram366_run8 : Option (Grid 11) := box17503_14_gram366_run8Rows.map Grid.ofRows
private theorem box17503_14_gram366_run8_eq : (box17503_14_gram366_run0.bind (run row17503Orientation.signs 8 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a89081)) = box17503_14_gram366_run8 := by decide +kernel

private def box17503_14_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram366_run8.bind (run row17503Orientation.signs 7 0xa120a21021a99276a251725121a0))).map Grid.toRows)
private def box17503_14_gram366_run16 : Option (Grid 11) := box17503_14_gram366_run16Rows.map Grid.ofRows
private theorem box17503_14_gram366_run16_eq : (box17503_14_gram366_run8.bind (run row17503Orientation.signs 7 0xa120a21021a99276a251725121a0)) = box17503_14_gram366_run16 := by decide +kernel

private theorem box17503_14_gram366_run : box17503_14_gram364_right.bind (run row17503Orientation.signs 23 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a8908121a0512091a850a890a1a981a0818031) = box17503_14_gram366_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a8908121a0512091a850a890a1a981a0818031 box17503_14_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a89081 box17503_14_gram366_run8_eq (box17503_14_gram366_run16_eq))

def box17503_14_gram366 : Tree 11 := .close 23 0xa120a21021a99276a251725121a0729697a175a192a1a251a98051a8908121a0512091a850a890a1a981a0818031
private theorem box17503_14_gram366_checked : box17503_14_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram366_run (by decide +kernel)

def box17503_14_gram364 : Tree 11 := .split 4 0x9083938191a8a285 1 8 (164730420639040) box17503_14_gram365 box17503_14_gram366
private theorem box17503_14_gram364_checked : box17503_14_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram363_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram364_run box17503_14_gram364_left_eq box17503_14_gram364_right_eq box17503_14_gram365_checked box17503_14_gram366_checked

private theorem box17503_14_gram367_run : box17503_14_gram363_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram363_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram363_right

private def box17503_14_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram363_right 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram367_left : Option (Grid 11) := box17503_14_gram367_leftRows.map Grid.ofRows
private theorem box17503_14_gram367_left_eq : splitChild? row17503Orientation.signs box17503_14_gram363_right 0 0 1 8 (164730420639040) false = box17503_14_gram367_left := by decide +kernel

private def box17503_14_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram363_right 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram367_right : Option (Grid 11) := box17503_14_gram367_rightRows.map Grid.ofRows
private theorem box17503_14_gram367_right_eq : splitChild? row17503Orientation.signs box17503_14_gram363_right 0 0 1 8 (164730420639040) true = box17503_14_gram367_right := by decide +kernel

private def box17503_14_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram367_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a98051a890a19041512050a8a984918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram368_run0 : Option (Grid 11) := box17503_14_gram368_run0Rows.map Grid.ofRows
private theorem box17503_14_gram368_run0_eq : (box17503_14_gram367_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a98051a890a19041512050a8a984918484a1a0818031)) = box17503_14_gram368_run0 := by decide +kernel

private def box17503_14_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram368_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a98051a890a1))).map Grid.toRows)
private def box17503_14_gram368_run8 : Option (Grid 11) := box17503_14_gram368_run8Rows.map Grid.ofRows
private theorem box17503_14_gram368_run8_eq : (box17503_14_gram368_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a98051a890a1)) = box17503_14_gram368_run8 := by decide +kernel

private def box17503_14_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram368_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_14_gram368_run16 : Option (Grid 11) := box17503_14_gram368_run16Rows.map Grid.ofRows
private theorem box17503_14_gram368_run16_eq : (box17503_14_gram368_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_14_gram368_run16 := by decide +kernel

private theorem box17503_14_gram368_run : box17503_14_gram367_left.bind (run row17503Orientation.signs 20 0x21a77296a28592a1a25182a021a097a1a251a98051a890a19041512050a8a984918484a1a0818031) = box17503_14_gram368_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a1a25182a021a097a1a251a98051a890a19041512050a8a984918484a1a0818031 box17503_14_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a1a25182a021a097a1a251a98051a890a1 box17503_14_gram368_run8_eq (box17503_14_gram368_run16_eq))

def box17503_14_gram368 : Tree 11 := .close 20 0x21a77296a28592a1a25182a021a097a1a251a98051a890a19041512050a8a984918484a1a0818031
private theorem box17503_14_gram368_checked : box17503_14_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram367_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram368_run (by decide +kernel)

private def box17503_14_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram367_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031))).map Grid.toRows)
private def box17503_14_gram369_run0 : Option (Grid 11) := box17503_14_gram369_run0Rows.map Grid.ofRows
private theorem box17503_14_gram369_run0_eq : (box17503_14_gram367_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031)) = box17503_14_gram369_run0 := by decide +kernel

private def box17503_14_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram369_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041))).map Grid.toRows)
private def box17503_14_gram369_run8 : Option (Grid 11) := box17503_14_gram369_run8Rows.map Grid.ofRows
private theorem box17503_14_gram369_run8_eq : (box17503_14_gram369_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041)) = box17503_14_gram369_run8 := by decide +kernel

private def box17503_14_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram369_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a1))).map Grid.toRows)
private def box17503_14_gram369_run16 : Option (Grid 11) := box17503_14_gram369_run16Rows.map Grid.ofRows
private theorem box17503_14_gram369_run16_eq : (box17503_14_gram369_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a285725182a021a097a1)) = box17503_14_gram369_run16 := by decide +kernel

private def box17503_14_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram369_run16.bind (run row17503Orientation.signs 3 0xa52121a05120))).map Grid.toRows)
private def box17503_14_gram369_run24 : Option (Grid 11) := box17503_14_gram369_run24Rows.map Grid.ofRows
private theorem box17503_14_gram369_run24_eq : (box17503_14_gram369_run16.bind (run row17503Orientation.signs 3 0xa52121a05120)) = box17503_14_gram369_run24 := by decide +kernel

private theorem box17503_14_gram369_run : box17503_14_gram367_right.bind (run row17503Orientation.signs 27 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031) = box17503_14_gram369_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031 box17503_14_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a9419041 box17503_14_gram369_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa52121a05120a21021a99276a285725182a021a097a1 box17503_14_gram369_run16_eq (box17503_14_gram369_run24_eq)))

def box17503_14_gram369 : Tree 11 := .close 27 0xa52121a05120a21021a99276a285725182a021a097a175a1a251a98051a8908490a1a941904121a0512050a8918484a140a1a0818031
private theorem box17503_14_gram369_checked : box17503_14_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram367_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram369_run (by decide +kernel)

def box17503_14_gram367 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram368 box17503_14_gram369
private theorem box17503_14_gram367_checked : box17503_14_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram363_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram367_run box17503_14_gram367_left_eq box17503_14_gram367_right_eq box17503_14_gram368_checked box17503_14_gram369_checked

def box17503_14_gram363 : Tree 11 := .split 1 0xa041 8 10 (-139024183135517) box17503_14_gram364 box17503_14_gram367
private theorem box17503_14_gram363_checked : box17503_14_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram355_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram363_run box17503_14_gram363_left_eq box17503_14_gram363_right_eq box17503_14_gram364_checked box17503_14_gram367_checked

def box17503_14_gram355 : Tree 11 := .split 4 0x4031438184a18031 1 10 (65054350993799) box17503_14_gram356 box17503_14_gram363
private theorem box17503_14_gram355_checked : box17503_14_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram354_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram355_run box17503_14_gram355_left_eq box17503_14_gram355_right_eq box17503_14_gram356_checked box17503_14_gram363_checked

private def box17503_14_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram354_right.bind (run row17503Orientation.signs 4 0x9041403143818431))).map Grid.toRows)
private def box17503_14_gram370_run0 : Option (Grid 11) := box17503_14_gram370_run0Rows.map Grid.ofRows
private theorem box17503_14_gram370_run0_eq : (box17503_14_gram354_right.bind (run row17503Orientation.signs 4 0x9041403143818431)) = box17503_14_gram370_run0 := by decide +kernel

private theorem box17503_14_gram370_run : box17503_14_gram354_right.bind (run row17503Orientation.signs 4 0x9041403143818431) = box17503_14_gram370_run0 :=
  box17503_14_gram370_run0_eq

private def box17503_14_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram370_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram370_left : Option (Grid 11) := box17503_14_gram370_leftRows.map Grid.ofRows
private theorem box17503_14_gram370_left_eq : splitChild? row17503Orientation.signs box17503_14_gram370_run0 0 0 1 10 (65054350993799) false = box17503_14_gram370_left := by decide +kernel

private def box17503_14_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram370_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram370_right : Option (Grid 11) := box17503_14_gram370_rightRows.map Grid.ofRows
private theorem box17503_14_gram370_right_eq : splitChild? row17503Orientation.signs box17503_14_gram370_run0 0 0 1 10 (65054350993799) true = box17503_14_gram370_right := by decide +kernel

private def box17503_14_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram370_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram371_run0 : Option (Grid 11) := box17503_14_gram371_run0Rows.map Grid.ofRows
private theorem box17503_14_gram371_run0_eq : (box17503_14_gram370_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram371_run0 := by decide +kernel

private theorem box17503_14_gram371_run : box17503_14_gram370_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram371_run0 :=
  box17503_14_gram371_run0_eq

private def box17503_14_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram371_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram371_left : Option (Grid 11) := box17503_14_gram371_leftRows.map Grid.ofRows
private theorem box17503_14_gram371_left_eq : splitChild? row17503Orientation.signs box17503_14_gram371_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram371_left := by decide +kernel

private def box17503_14_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram371_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram371_right : Option (Grid 11) := box17503_14_gram371_rightRows.map Grid.ofRows
private theorem box17503_14_gram371_right_eq : splitChild? row17503Orientation.signs box17503_14_gram371_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram371_right := by decide +kernel

private def box17503_14_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram371_left.bind (run row17503Orientation.signs 2 0xa28584a1))).map Grid.toRows)
private def box17503_14_gram372_run0 : Option (Grid 11) := box17503_14_gram372_run0Rows.map Grid.ofRows
private theorem box17503_14_gram372_run0_eq : (box17503_14_gram371_left.bind (run row17503Orientation.signs 2 0xa28584a1)) = box17503_14_gram372_run0 := by decide +kernel

private theorem box17503_14_gram372_run : box17503_14_gram371_left.bind (run row17503Orientation.signs 2 0xa28584a1) = box17503_14_gram372_run0 :=
  box17503_14_gram372_run0_eq

private def box17503_14_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram372_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram372_left : Option (Grid 11) := box17503_14_gram372_leftRows.map Grid.ofRows
private theorem box17503_14_gram372_left_eq : splitChild? row17503Orientation.signs box17503_14_gram372_run0 0 0 1 8 (188687280159868) false = box17503_14_gram372_left := by decide +kernel

private def box17503_14_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram372_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram372_right : Option (Grid 11) := box17503_14_gram372_rightRows.map Grid.ofRows
private theorem box17503_14_gram372_right_eq : splitChild? row17503Orientation.signs box17503_14_gram372_run0 0 0 1 8 (188687280159868) true = box17503_14_gram372_right := by decide +kernel

private def box17503_14_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram372_left.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031))).map Grid.toRows)
private def box17503_14_gram373_run0 : Option (Grid 11) := box17503_14_gram373_run0Rows.map Grid.ofRows
private theorem box17503_14_gram373_run0_eq : (box17503_14_gram372_left.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031)) = box17503_14_gram373_run0 := by decide +kernel

private def box17503_14_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram373_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980))).map Grid.toRows)
private def box17503_14_gram373_run8 : Option (Grid 11) := box17503_14_gram373_run8Rows.map Grid.ofRows
private theorem box17503_14_gram373_run8_eq : (box17503_14_gram373_run0.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980)) = box17503_14_gram373_run8 := by decide +kernel

private def box17503_14_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram373_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a251))).map Grid.toRows)
private def box17503_14_gram373_run16 : Option (Grid 11) := box17503_14_gram373_run16Rows.map Grid.ofRows
private theorem box17503_14_gram373_run16_eq : (box17503_14_gram373_run8.bind (run row17503Orientation.signs 8 0x752121a0512021a97296927697a175a192a172a1a251)) = box17503_14_gram373_run16 := by decide +kernel

private def box17503_14_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram373_run16.bind (run row17503Orientation.signs 3 0x752121a05120))).map Grid.toRows)
private def box17503_14_gram373_run24 : Option (Grid 11) := box17503_14_gram373_run24Rows.map Grid.ofRows
private theorem box17503_14_gram373_run24_eq : (box17503_14_gram373_run16.bind (run row17503Orientation.signs 3 0x752121a05120)) = box17503_14_gram373_run24 := by decide +kernel

private theorem box17503_14_gram373_run : box17503_14_gram372_left.bind (run row17503Orientation.signs 27 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031) = box17503_14_gram373_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031 box17503_14_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980 box17503_14_gram373_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x752121a0512021a97296927697a175a192a172a1a251 box17503_14_gram373_run16_eq (box17503_14_gram373_run24_eq)))

def box17503_14_gram373 : Tree 11 := .close 27 0x752121a0512021a97296927697a175a192a172a1a25121a0a98051a8908490a1a0414031a980512050a8918484a140a14381a0818031
private theorem box17503_14_gram373_checked : box17503_14_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram373_run (by decide +kernel)

private def box17503_14_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram372_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031))).map Grid.toRows)
private def box17503_14_gram374_run0 : Option (Grid 11) := box17503_14_gram374_run0Rows.map Grid.ofRows
private theorem box17503_14_gram374_run0_eq : (box17503_14_gram372_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031)) = box17503_14_gram374_run0 := by decide +kernel

private def box17503_14_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram374_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120))).map Grid.toRows)
private def box17503_14_gram374_run8 : Option (Grid 11) := box17503_14_gram374_run8Rows.map Grid.ofRows
private theorem box17503_14_gram374_run8_eq : (box17503_14_gram374_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a25121a05120)) = box17503_14_gram374_run8 := by decide +kernel

private theorem box17503_14_gram374_run : box17503_14_gram372_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031) = box17503_14_gram374_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031 box17503_14_gram374_run0_eq (box17503_14_gram374_run8_eq)

def box17503_14_gram374 : Tree 11 := .close 15 0x927697a192a172a1a25121a0512051a850a8a984918484a1a08184318031
private theorem box17503_14_gram374_checked : box17503_14_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram372_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram374_run (by decide +kernel)

def box17503_14_gram372 : Tree 11 := .split 2 0xa28584a1 1 8 (188687280159868) box17503_14_gram373 box17503_14_gram374
private theorem box17503_14_gram372_checked : box17503_14_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram371_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram372_run box17503_14_gram372_left_eq box17503_14_gram372_right_eq box17503_14_gram373_checked box17503_14_gram374_checked

private def box17503_14_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram371_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_14_gram375_run0 : Option (Grid 11) := box17503_14_gram375_run0Rows.map Grid.ofRows
private theorem box17503_14_gram375_run0_eq : (box17503_14_gram371_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_14_gram375_run0 := by decide +kernel

private theorem box17503_14_gram375_run : box17503_14_gram371_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_14_gram375_run0 :=
  box17503_14_gram375_run0_eq

private def box17503_14_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram375_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram375_left : Option (Grid 11) := box17503_14_gram375_leftRows.map Grid.ofRows
private theorem box17503_14_gram375_left_eq : splitChild? row17503Orientation.signs box17503_14_gram375_run0 0 0 1 8 (188687280159868) false = box17503_14_gram375_left := by decide +kernel

private def box17503_14_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram375_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram375_right : Option (Grid 11) := box17503_14_gram375_rightRows.map Grid.ofRows
private theorem box17503_14_gram375_right_eq : splitChild? row17503Orientation.signs box17503_14_gram375_run0 0 0 1 8 (188687280159868) true = box17503_14_gram375_right := by decide +kernel

private def box17503_14_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram375_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a8403121a0512050a884a14381a08140818031))).map Grid.toRows)
private def box17503_14_gram376_run0 : Option (Grid 11) := box17503_14_gram376_run0Rows.map Grid.ofRows
private theorem box17503_14_gram376_run0_eq : (box17503_14_gram375_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a8403121a0512050a884a14381a08140818031)) = box17503_14_gram376_run0 := by decide +kernel

private def box17503_14_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram376_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a84031))).map Grid.toRows)
private def box17503_14_gram376_run8 : Option (Grid 11) := box17503_14_gram376_run8Rows.map Grid.ofRows
private theorem box17503_14_gram376_run8_eq : (box17503_14_gram376_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a84031)) = box17503_14_gram376_run8 := by decide +kernel

private def box17503_14_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram376_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a1a2517251))).map Grid.toRows)
private def box17503_14_gram376_run16 : Option (Grid 11) := box17503_14_gram376_run16Rows.map Grid.ofRows
private theorem box17503_14_gram376_run16_eq : (box17503_14_gram376_run8.bind (run row17503Orientation.signs 6 0xa21021a9927697a1a2517251)) = box17503_14_gram376_run16 := by decide +kernel

private theorem box17503_14_gram376_run : box17503_14_gram375_left.bind (run row17503Orientation.signs 22 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a8403121a0512050a884a14381a08140818031) = box17503_14_gram376_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a8403121a0512050a884a14381a08140818031 box17503_14_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a84031 box17503_14_gram376_run8_eq (box17503_14_gram376_run16_eq))

def box17503_14_gram376 : Tree 11 := .close 22 0xa21021a9927697a1a251725121a0a980908475a190a1a25151a8403121a0512050a884a14381a08140818031
private theorem box17503_14_gram376_checked : box17503_14_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram375_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram376_run (by decide +kernel)

private def box17503_14_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram375_right.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a850a8918484a140a14381a08184318031))).map Grid.toRows)
private def box17503_14_gram377_run0 : Option (Grid 11) := box17503_14_gram377_run0Rows.map Grid.ofRows
private theorem box17503_14_gram377_run0_eq : (box17503_14_gram375_right.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a850a8918484a140a14381a08184318031)) = box17503_14_gram377_run0 := by decide +kernel

private def box17503_14_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram377_run0.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a8))).map Grid.toRows)
private def box17503_14_gram377_run8 : Option (Grid 11) := box17503_14_gram377_run8Rows.map Grid.ofRows
private theorem box17503_14_gram377_run8_eq : (box17503_14_gram377_run0.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a8)) = box17503_14_gram377_run8 := by decide +kernel

private def box17503_14_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram377_run8.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a89084))).map Grid.toRows)
private def box17503_14_gram377_run16 : Option (Grid 11) := box17503_14_gram377_run16Rows.map Grid.ofRows
private theorem box17503_14_gram377_run16_eq : (box17503_14_gram377_run8.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a89084)) = box17503_14_gram377_run16 := by decide +kernel

private def box17503_14_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram377_run16.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a1))).map Grid.toRows)
private def box17503_14_gram377_run24 : Option (Grid 11) := box17503_14_gram377_run24Rows.map Grid.ofRows
private theorem box17503_14_gram377_run24_eq : (box17503_14_gram377_run16.bind (run row17503Orientation.signs 8 0x715275a121a0512021a950a87296927697a192a1)) = box17503_14_gram377_run24 := by decide +kernel

private def box17503_14_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram377_run24.bind (run row17503Orientation.signs 2 0x715275a1))).map Grid.toRows)
private def box17503_14_gram377_run32 : Option (Grid 11) := box17503_14_gram377_run32Rows.map Grid.ofRows
private theorem box17503_14_gram377_run32_eq : (box17503_14_gram377_run24.bind (run row17503Orientation.signs 2 0x715275a1)) = box17503_14_gram377_run32 := by decide +kernel

private theorem box17503_14_gram377_run : box17503_14_gram375_right.bind (run row17503Orientation.signs 34 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a850a8918484a140a14381a08184318031) = box17503_14_gram377_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a850a8918484a140a14381a08184318031 box17503_14_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a8 box17503_14_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a89084 box17503_14_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x715275a121a0512021a950a87296927697a192a1 box17503_14_gram377_run24_eq (box17503_14_gram377_run32_eq))))

def box17503_14_gram377 : Tree 11 := .close 34 0x715275a121a0512021a950a87296927697a192a172a1a251a041403121a0a98051a8908490a14381a251a041403121a0512051a850a8918484a140a14381a08184318031
private theorem box17503_14_gram377_checked : box17503_14_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram375_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram377_run (by decide +kernel)

def box17503_14_gram375 : Tree 11 := .split 2 0xa94191a8 1 8 (188687280159868) box17503_14_gram376 box17503_14_gram377
private theorem box17503_14_gram375_checked : box17503_14_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram371_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram375_run box17503_14_gram375_left_eq box17503_14_gram375_right_eq box17503_14_gram376_checked box17503_14_gram377_checked

def box17503_14_gram371 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-139024183135517) box17503_14_gram372 box17503_14_gram375
private theorem box17503_14_gram371_checked : box17503_14_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram370_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram371_run box17503_14_gram371_left_eq box17503_14_gram371_right_eq box17503_14_gram372_checked box17503_14_gram375_checked

private def box17503_14_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram370_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram378_run0 : Option (Grid 11) := box17503_14_gram378_run0Rows.map Grid.ofRows
private theorem box17503_14_gram378_run0_eq : (box17503_14_gram370_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram378_run0 := by decide +kernel

private theorem box17503_14_gram378_run : box17503_14_gram370_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram378_run0 :=
  box17503_14_gram378_run0_eq

private def box17503_14_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram378_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram378_left : Option (Grid 11) := box17503_14_gram378_leftRows.map Grid.ofRows
private theorem box17503_14_gram378_left_eq : splitChild? row17503Orientation.signs box17503_14_gram378_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram378_left := by decide +kernel

private def box17503_14_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram378_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram378_right : Option (Grid 11) := box17503_14_gram378_rightRows.map Grid.ofRows
private theorem box17503_14_gram378_right_eq : splitChild? row17503Orientation.signs box17503_14_gram378_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram378_right := by decide +kernel

private def box17503_14_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram378_left.bind (run row17503Orientation.signs 8 0xa0414031321097a14381a94121a091a8a28584a1a081))).map Grid.toRows)
private def box17503_14_gram379_run0 : Option (Grid 11) := box17503_14_gram379_run0Rows.map Grid.ofRows
private theorem box17503_14_gram379_run0_eq : (box17503_14_gram378_left.bind (run row17503Orientation.signs 8 0xa0414031321097a14381a94121a091a8a28584a1a081)) = box17503_14_gram379_run0 := by decide +kernel

private def box17503_14_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram379_run0.bind (run row17503Orientation.signs 3 0xa04140313210))).map Grid.toRows)
private def box17503_14_gram379_run8 : Option (Grid 11) := box17503_14_gram379_run8Rows.map Grid.ofRows
private theorem box17503_14_gram379_run8_eq : (box17503_14_gram379_run0.bind (run row17503Orientation.signs 3 0xa04140313210)) = box17503_14_gram379_run8 := by decide +kernel

private theorem box17503_14_gram379_run : box17503_14_gram378_left.bind (run row17503Orientation.signs 11 0xa0414031321097a14381a94121a091a8a28584a1a081) = box17503_14_gram379_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa0414031321097a14381a94121a091a8a28584a1a081 box17503_14_gram379_run0_eq (box17503_14_gram379_run8_eq)

private def box17503_14_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram379_run8 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram379_left : Option (Grid 11) := box17503_14_gram379_leftRows.map Grid.ofRows
private theorem box17503_14_gram379_left_eq : splitChild? row17503Orientation.signs box17503_14_gram379_run8 0 0 1 8 (188687280159868) false = box17503_14_gram379_left := by decide +kernel

private def box17503_14_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram379_run8 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram379_right : Option (Grid 11) := box17503_14_gram379_rightRows.map Grid.ofRows
private theorem box17503_14_gram379_right_eq : splitChild? row17503Orientation.signs box17503_14_gram379_run8 0 0 1 8 (188687280159868) true = box17503_14_gram379_right := by decide +kernel

private def box17503_14_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram379_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a03210a285a0418231403121a04381a0818031))).map Grid.toRows)
private def box17503_14_gram380_run0 : Option (Grid 11) := box17503_14_gram380_run0Rows.map Grid.ofRows
private theorem box17503_14_gram380_run0_eq : (box17503_14_gram379_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a03210a285a0418231403121a04381a0818031)) = box17503_14_gram380_run0 := by decide +kernel

private def box17503_14_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram380_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121a03210))).map Grid.toRows)
private def box17503_14_gram380_run8 : Option (Grid 11) := box17503_14_gram380_run8Rows.map Grid.ofRows
private theorem box17503_14_gram380_run8_eq : (box17503_14_gram380_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121a03210)) = box17503_14_gram380_run8 := by decide +kernel

private theorem box17503_14_gram380_run : box17503_14_gram379_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a1823121a03210a285a0418231403121a04381a0818031) = box17503_14_gram380_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1823121a03210a285a0418231403121a04381a0818031 box17503_14_gram380_run0_eq (box17503_14_gram380_run8_eq)

def box17503_14_gram380 : Tree 11 := .close 15 0x21a77296a28592a1823121a03210a285a0418231403121a04381a0818031
private theorem box17503_14_gram380_checked : box17503_14_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram379_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram380_run (by decide +kernel)

private def box17503_14_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram379_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512050a851989184a084a08184318031))).map Grid.toRows)
private def box17503_14_gram381_run0 : Option (Grid 11) := box17503_14_gram381_run0Rows.map Grid.ofRows
private theorem box17503_14_gram381_run0_eq : (box17503_14_gram379_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0512050a851989184a084a08184318031)) = box17503_14_gram381_run0 := by decide +kernel

private def box17503_14_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram381_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_14_gram381_run8 : Option (Grid 11) := box17503_14_gram381_run8Rows.map Grid.ofRows
private theorem box17503_14_gram381_run8_eq : (box17503_14_gram381_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_14_gram381_run8 := by decide +kernel

private theorem box17503_14_gram381_run : box17503_14_gram379_right.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0512050a851989184a084a08184318031) = box17503_14_gram381_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0512050a851989184a084a08184318031 box17503_14_gram381_run0_eq (box17503_14_gram381_run8_eq)

def box17503_14_gram381 : Tree 11 := .close 14 0x927697a192a172a1a25121a0512050a851989184a084a08184318031
private theorem box17503_14_gram381_checked : box17503_14_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram379_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram381_run (by decide +kernel)

def box17503_14_gram379 : Tree 11 := .split 11 0xa0414031321097a14381a94121a091a8a28584a1a081 1 8 (188687280159868) box17503_14_gram380 box17503_14_gram381
private theorem box17503_14_gram379_checked : box17503_14_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram378_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram379_run box17503_14_gram379_left_eq box17503_14_gram379_right_eq box17503_14_gram380_checked box17503_14_gram381_checked

private def box17503_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram378_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram382_run0 : Option (Grid 11) := box17503_14_gram382_run0Rows.map Grid.ofRows
private theorem box17503_14_gram382_run0_eq : (box17503_14_gram378_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram382_run0 := by decide +kernel

private theorem box17503_14_gram382_run : box17503_14_gram378_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram382_run0 :=
  box17503_14_gram382_run0_eq

private def box17503_14_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram382_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram382_left : Option (Grid 11) := box17503_14_gram382_leftRows.map Grid.ofRows
private theorem box17503_14_gram382_left_eq : splitChild? row17503Orientation.signs box17503_14_gram382_run0 0 0 1 8 (188687280159868) false = box17503_14_gram382_left := by decide +kernel

private def box17503_14_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram382_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram382_right : Option (Grid 11) := box17503_14_gram382_rightRows.map Grid.ofRows
private theorem box17503_14_gram382_right_eq : splitChild? row17503Orientation.signs box17503_14_gram382_run0 0 0 1 8 (188687280159868) true = box17503_14_gram382_right := by decide +kernel

private def box17503_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram382_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031438153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram383_run0 : Option (Grid 11) := box17503_14_gram383_run0Rows.map Grid.ofRows
private theorem box17503_14_gram383_run0_eq : (box17503_14_gram382_left.bind (run row17503Orientation.signs 8 0x512050a8a0414031438153a851a884a1a3819381a0818031)) = box17503_14_gram383_run0 := by decide +kernel

private def box17503_14_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram383_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_14_gram383_run8 : Option (Grid 11) := box17503_14_gram383_run8Rows.map Grid.ofRows
private theorem box17503_14_gram383_run8_eq : (box17503_14_gram383_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_14_gram383_run8 := by decide +kernel

private theorem box17503_14_gram383_run : box17503_14_gram382_left.bind (run row17503Orientation.signs 12 0x512050a8a0414031438153a851a884a1a3819381a0818031) = box17503_14_gram383_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a0414031438153a851a884a1a3819381a0818031 box17503_14_gram383_run0_eq (box17503_14_gram383_run8_eq)

private def box17503_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram383_run8 0 0 1 10 (71218503672275) false).map Grid.toRows)
private def box17503_14_gram383_left : Option (Grid 11) := box17503_14_gram383_leftRows.map Grid.ofRows
private theorem box17503_14_gram383_left_eq : splitChild? row17503Orientation.signs box17503_14_gram383_run8 0 0 1 10 (71218503672275) false = box17503_14_gram383_left := by decide +kernel

private def box17503_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram383_run8 0 0 1 10 (71218503672275) true).map Grid.toRows)
private def box17503_14_gram383_right : Option (Grid 11) := box17503_14_gram383_rightRows.map Grid.ofRows
private theorem box17503_14_gram383_right_eq : splitChild? row17503Orientation.signs box17503_14_gram383_run8 0 0 1 10 (71218503672275) true = box17503_14_gram383_right := by decide +kernel

private def box17503_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram383_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1))).map Grid.toRows)
private def box17503_14_gram384_run0 : Option (Grid 11) := box17503_14_gram384_run0Rows.map Grid.ofRows
private theorem box17503_14_gram384_run0_eq : (box17503_14_gram383_left.bind (run row17503Orientation.signs 8 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1)) = box17503_14_gram384_run0 := by decide +kernel

private def box17503_14_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram384_run0.bind (run row17503Orientation.signs 7 0x927692a1a251725121a0729697a1))).map Grid.toRows)
private def box17503_14_gram384_run8 : Option (Grid 11) := box17503_14_gram384_run8Rows.map Grid.ofRows
private theorem box17503_14_gram384_run8_eq : (box17503_14_gram384_run0.bind (run row17503Orientation.signs 7 0x927692a1a251725121a0729697a1)) = box17503_14_gram384_run8 := by decide +kernel

private theorem box17503_14_gram384_run : box17503_14_gram383_left.bind (run row17503Orientation.signs 15 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1) = box17503_14_gram384_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1 box17503_14_gram384_run0_eq (box17503_14_gram384_run8_eq)

def box17503_14_gram384 : Tree 11 := .close 15 0x927692a1a251725121a0729697a175a192a1a251a94121a051a8918484a1
private theorem box17503_14_gram384_checked : box17503_14_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram384_run (by decide +kernel)

private def box17503_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram383_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251a94121a091a851a85198954354a1a081))).map Grid.toRows)
private def box17503_14_gram385_run0 : Option (Grid 11) := box17503_14_gram385_run0Rows.map Grid.ofRows
private theorem box17503_14_gram385_run0_eq : (box17503_14_gram383_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251a94121a091a851a85198954354a1a081)) = box17503_14_gram385_run0 := by decide +kernel

private def box17503_14_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram385_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251))).map Grid.toRows)
private def box17503_14_gram385_run8 : Option (Grid 11) := box17503_14_gram385_run8Rows.map Grid.ofRows
private theorem box17503_14_gram385_run8_eq : (box17503_14_gram385_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251)) = box17503_14_gram385_run8 := by decide +kernel

private def box17503_14_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram385_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251))).map Grid.toRows)
private def box17503_14_gram385_run16 : Option (Grid 11) := box17503_14_gram385_run16Rows.map Grid.ofRows
private theorem box17503_14_gram385_run16_eq : (box17503_14_gram385_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a2517251)) = box17503_14_gram385_run16 := by decide +kernel

private theorem box17503_14_gram385_run : box17503_14_gram383_right.bind (run row17503Orientation.signs 24 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251a94121a091a851a85198954354a1a081) = box17503_14_gram385_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251a94121a091a851a85198954354a1a081 box17503_14_gram385_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251 box17503_14_gram385_run8_eq (box17503_14_gram385_run16_eq))

def box17503_14_gram385 : Tree 11 := .close 24 0x21a7219772969276976292a1a251725121a07296927697a175a192a172a1a251a94121a091a851a85198954354a1a081
private theorem box17503_14_gram385_checked : box17503_14_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram383_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram385_run (by decide +kernel)

def box17503_14_gram383 : Tree 11 := .split 12 0x512050a8a0414031438153a851a884a1a3819381a0818031 1 10 (71218503672275) box17503_14_gram384 box17503_14_gram385
private theorem box17503_14_gram383_checked : box17503_14_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram382_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram383_run box17503_14_gram383_left_eq box17503_14_gram383_right_eq box17503_14_gram384_checked box17503_14_gram385_checked

private def box17503_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram382_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_14_gram386_run0 : Option (Grid 11) := box17503_14_gram386_run0Rows.map Grid.ofRows
private theorem box17503_14_gram386_run0_eq : (box17503_14_gram382_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031)) = box17503_14_gram386_run0 := by decide +kernel

private def box17503_14_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram386_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a384))).map Grid.toRows)
private def box17503_14_gram386_run8 : Option (Grid 11) := box17503_14_gram386_run8Rows.map Grid.ofRows
private theorem box17503_14_gram386_run8_eq : (box17503_14_gram386_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a384)) = box17503_14_gram386_run8 := by decide +kernel

private def box17503_14_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram386_run8.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041))).map Grid.toRows)
private def box17503_14_gram386_run16 : Option (Grid 11) := box17503_14_gram386_run16Rows.map Grid.ofRows
private theorem box17503_14_gram386_run16_eq : (box17503_14_gram386_run8.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041)) = box17503_14_gram386_run16 := by decide +kernel

private def box17503_14_gram386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram386_run16.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a31032105198))).map Grid.toRows)
private def box17503_14_gram386_run24 : Option (Grid 11) := box17503_14_gram386_run24Rows.map Grid.ofRows
private theorem box17503_14_gram386_run24_eq : (box17503_14_gram386_run16.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a31032105198)) = box17503_14_gram386_run24 := by decide +kernel

private def box17503_14_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram386_run24.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a1))).map Grid.toRows)
private def box17503_14_gram386_run32 : Option (Grid 11) := box17503_14_gram386_run32Rows.map Grid.ofRows
private theorem box17503_14_gram386_run32_eq : (box17503_14_gram386_run24.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a821a77296927682a5a28592a1)) = box17503_14_gram386_run32 := by decide +kernel

private def box17503_14_gram386_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram386_run32.bind (run row17503Orientation.signs 4 0xa852a27182312130))).map Grid.toRows)
private def box17503_14_gram386_run40 : Option (Grid 11) := box17503_14_gram386_run40Rows.map Grid.ofRows
private theorem box17503_14_gram386_run40_eq : (box17503_14_gram386_run32.bind (run row17503Orientation.signs 4 0xa852a27182312130)) = box17503_14_gram386_run40 := by decide +kernel

private theorem box17503_14_gram386_run : box17503_14_gram382_right.bind (run row17503Orientation.signs 44 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031) = box17503_14_gram386_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031 box17503_14_gram386_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a384 box17503_14_gram386_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041 box17503_14_gram386_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a31032105198 box17503_14_gram386_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a27182312130321032a821a77296927682a5a28592a1 box17503_14_gram386_run32_eq (box17503_14_gram386_run40_eq)))))

def box17503_14_gram386 : Tree 11 := .close 44 0xa852a27182312130321032a821a77296927682a5a28592a172a1a271a251823121a0a310321051987296954397a154a192a1a251a941a041403121a0512053a891a851a850a8a3849384918484a1a3814381a08184318031
private theorem box17503_14_gram386_checked : box17503_14_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram382_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram386_run (by decide +kernel)

def box17503_14_gram382 : Tree 11 := .split 1 0x91a8 1 8 (188687280159868) box17503_14_gram383 box17503_14_gram386
private theorem box17503_14_gram382_checked : box17503_14_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram378_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram382_run box17503_14_gram382_left_eq box17503_14_gram382_right_eq box17503_14_gram383_checked box17503_14_gram386_checked

def box17503_14_gram378 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-139024183135517) box17503_14_gram379 box17503_14_gram382
private theorem box17503_14_gram378_checked : box17503_14_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram370_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram378_run box17503_14_gram378_left_eq box17503_14_gram378_right_eq box17503_14_gram379_checked box17503_14_gram382_checked

def box17503_14_gram370 : Tree 11 := .split 4 0x9041403143818431 1 10 (65054350993799) box17503_14_gram371 box17503_14_gram378
private theorem box17503_14_gram370_checked : box17503_14_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram354_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram370_run box17503_14_gram370_left_eq box17503_14_gram370_right_eq box17503_14_gram371_checked box17503_14_gram378_checked

def box17503_14_gram354 : Tree 11 := .split 1 0xa285 1 8 (176708850399454) box17503_14_gram355 box17503_14_gram370
theorem box17503_14_gram354_checked : box17503_14_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram353_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram354_run box17503_14_gram354_left_eq box17503_14_gram354_right_eq box17503_14_gram355_checked box17503_14_gram370_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
