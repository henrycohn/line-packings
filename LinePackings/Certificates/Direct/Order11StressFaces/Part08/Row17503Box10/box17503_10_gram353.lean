module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram352_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram353_run0 : Option (Grid 11) := box17503_10_gram353_run0Rows.map Grid.ofRows
private theorem box17503_10_gram353_run0_eq : (box17503_10_gram352_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram353_run0 := by decide +kernel

private theorem box17503_10_gram353_run : box17503_10_gram352_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_10_gram353_run0 :=
  box17503_10_gram353_run0_eq

private def box17503_10_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram353_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram353_left : Option (Grid 11) := box17503_10_gram353_leftRows.map Grid.ofRows
private theorem box17503_10_gram353_left_eq : splitChild? row17503Orientation.signs box17503_10_gram353_run0 0 0 1 8 (174642295447019) false = box17503_10_gram353_left := by decide +kernel

private def box17503_10_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram353_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram353_right : Option (Grid 11) := box17503_10_gram353_rightRows.map Grid.ofRows
private theorem box17503_10_gram353_right_eq : splitChild? row17503Orientation.signs box17503_10_gram353_run0 0 0 1 8 (174642295447019) true = box17503_10_gram353_right := by decide +kernel

private def box17503_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram353_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram354_run0 : Option (Grid 11) := box17503_10_gram354_run0Rows.map Grid.ofRows
private theorem box17503_10_gram354_run0_eq : (box17503_10_gram353_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram354_run0 := by decide +kernel

private theorem box17503_10_gram354_run : box17503_10_gram353_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram354_run0 :=
  box17503_10_gram354_run0_eq

private def box17503_10_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram354_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram354_left : Option (Grid 11) := box17503_10_gram354_leftRows.map Grid.ofRows
private theorem box17503_10_gram354_left_eq : splitChild? row17503Orientation.signs box17503_10_gram354_run0 0 0 1 10 (86218335450390) false = box17503_10_gram354_left := by decide +kernel

private def box17503_10_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram354_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram354_right : Option (Grid 11) := box17503_10_gram354_rightRows.map Grid.ofRows
private theorem box17503_10_gram354_right_eq : splitChild? row17503Orientation.signs box17503_10_gram354_run0 0 0 1 10 (86218335450390) true = box17503_10_gram354_right := by decide +kernel

private theorem box17503_10_gram355_run : box17503_10_gram354_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram354_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram354_left

private def box17503_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram354_left 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram355_left : Option (Grid 11) := box17503_10_gram355_leftRows.map Grid.ofRows
private theorem box17503_10_gram355_left_eq : splitChild? row17503Orientation.signs box17503_10_gram354_left 0 0 8 10 (-136319630653018) false = box17503_10_gram355_left := by decide +kernel

private def box17503_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram354_left 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram355_right : Option (Grid 11) := box17503_10_gram355_rightRows.map Grid.ofRows
private theorem box17503_10_gram355_right_eq : splitChild? row17503Orientation.signs box17503_10_gram354_left 0 0 8 10 (-136319630653018) true = box17503_10_gram355_right := by decide +kernel

private def box17503_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram355_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a8a28584a1))).map Grid.toRows)
private def box17503_10_gram356_run0 : Option (Grid 11) := box17503_10_gram356_run0Rows.map Grid.ofRows
private theorem box17503_10_gram356_run0_eq : (box17503_10_gram355_left.bind (run row17503Orientation.signs 8 0xa341a0414031908393814381a94191a8a28584a1)) = box17503_10_gram356_run0 := by decide +kernel

private def box17503_10_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram356_run0.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box17503_10_gram356_run8 : Option (Grid 11) := box17503_10_gram356_run8Rows.map Grid.ofRows
private theorem box17503_10_gram356_run8_eq : (box17503_10_gram356_run0.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_10_gram356_run8 := by decide +kernel

private theorem box17503_10_gram356_run : box17503_10_gram355_left.bind (run row17503Orientation.signs 10 0xa341a0414031908393814381a94191a8a28584a1) = box17503_10_gram356_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa341a0414031908393814381a94191a8a28584a1 box17503_10_gram356_run0_eq (box17503_10_gram356_run8_eq)

private def box17503_10_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram356_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram356_left : Option (Grid 11) := box17503_10_gram356_leftRows.map Grid.ofRows
private theorem box17503_10_gram356_left_eq : splitChild? row17503Orientation.signs box17503_10_gram356_run8 0 0 1 8 (162490318342379) false = box17503_10_gram356_left := by decide +kernel

private def box17503_10_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram356_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram356_right : Option (Grid 11) := box17503_10_gram356_rightRows.map Grid.ofRows
private theorem box17503_10_gram356_right_eq : splitChild? row17503Orientation.signs box17503_10_gram356_run8 0 0 1 8 (162490318342379) true = box17503_10_gram356_right := by decide +kernel

private def box17503_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram356_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285908482a0512050a884a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram357_run0 : Option (Grid 11) := box17503_10_gram357_run0Rows.map Grid.ofRows
private theorem box17503_10_gram357_run0_eq : (box17503_10_gram356_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a285908482a0512050a884a190a140a1a0818031)) = box17503_10_gram357_run0 := by decide +kernel

private def box17503_10_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram357_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a2859084))).map Grid.toRows)
private def box17503_10_gram357_run8 : Option (Grid 11) := box17503_10_gram357_run8Rows.map Grid.ofRows
private theorem box17503_10_gram357_run8_eq : (box17503_10_gram357_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8a2859084)) = box17503_10_gram357_run8 := by decide +kernel

private def box17503_10_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram357_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_10_gram357_run16 : Option (Grid 11) := box17503_10_gram357_run16Rows.map Grid.ofRows
private theorem box17503_10_gram357_run16_eq : (box17503_10_gram357_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_10_gram357_run16 := by decide +kernel

private theorem box17503_10_gram357_run : box17503_10_gram356_left.bind (run row17503Orientation.signs 18 0x927697a192a172a1a25121a0a98051a8a285908482a0512050a884a190a140a1a0818031) = box17503_10_gram357_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a25121a0a98051a8a285908482a0512050a884a190a140a1a0818031 box17503_10_gram357_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a25121a0a98051a8a2859084 box17503_10_gram357_run8_eq (box17503_10_gram357_run16_eq))

def box17503_10_gram357 : Tree 11 := .close 18 0x927697a192a172a1a25121a0a98051a8a285908482a0512050a884a190a140a1a0818031
private theorem box17503_10_gram357_checked : box17503_10_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram356_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram357_run (by decide +kernel)

private def box17503_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram356_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041403153a891a851a8a381438184318031))).map Grid.toRows)
private def box17503_10_gram358_run0 : Option (Grid 11) := box17503_10_gram358_run0Rows.map Grid.ofRows
private theorem box17503_10_gram358_run0_eq : (box17503_10_gram356_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041403153a891a851a8a381438184318031)) = box17503_10_gram358_run0 := by decide +kernel

private def box17503_10_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram358_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041))).map Grid.toRows)
private def box17503_10_gram358_run8 : Option (Grid 11) := box17503_10_gram358_run8Rows.map Grid.ofRows
private theorem box17503_10_gram358_run8_eq : (box17503_10_gram358_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041)) = box17503_10_gram358_run8 := by decide +kernel

private def box17503_10_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram358_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a1))).map Grid.toRows)
private def box17503_10_gram358_run16 : Option (Grid 11) := box17503_10_gram358_run16Rows.map Grid.ofRows
private theorem box17503_10_gram358_run16_eq : (box17503_10_gram358_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857251823121a075a1a251321051a85198954354a1)) = box17503_10_gram358_run16 := by decide +kernel

private def box17503_10_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram358_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a28572518231))).map Grid.toRows)
private def box17503_10_gram358_run24 : Option (Grid 11) := box17503_10_gram358_run24Rows.map Grid.ofRows
private theorem box17503_10_gram358_run24_eq : (box17503_10_gram358_run16.bind (run row17503Orientation.signs 6 0xa21021a99276a28572518231)) = box17503_10_gram358_run24 := by decide +kernel

private theorem box17503_10_gram358_run : box17503_10_gram356_right.bind (run row17503Orientation.signs 30 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041403153a891a851a8a381438184318031) = box17503_10_gram358_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041403153a891a851a8a381438184318031 box17503_10_gram358_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041 box17503_10_gram358_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2857251823121a075a1a251321051a85198954354a1 box17503_10_gram358_run16_eq (box17503_10_gram358_run24_eq)))

def box17503_10_gram358 : Tree 11 := .close 30 0xa21021a99276a2857251823121a075a1a251321051a85198954354a121a0512050a897a19381a081a941a041403153a891a851a8a381438184318031
private theorem box17503_10_gram358_checked : box17503_10_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram356_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram358_run (by decide +kernel)

def box17503_10_gram356 : Tree 11 := .split 10 0xa341a0414031908393814381a94191a8a28584a1 1 8 (162490318342379) box17503_10_gram357 box17503_10_gram358
private theorem box17503_10_gram356_checked : box17503_10_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram355_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram356_run box17503_10_gram356_left_eq box17503_10_gram356_right_eq box17503_10_gram357_checked box17503_10_gram358_checked

private def box17503_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram355_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381))).map Grid.toRows)
private def box17503_10_gram359_run0 : Option (Grid 11) := box17503_10_gram359_run0Rows.map Grid.ofRows
private theorem box17503_10_gram359_run0_eq : (box17503_10_gram355_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381)) = box17503_10_gram359_run0 := by decide +kernel

private theorem box17503_10_gram359_run : box17503_10_gram355_right.bind (run row17503Orientation.signs 5 0x75a1a03175a851a8a381) = box17503_10_gram359_run0 :=
  box17503_10_gram359_run0_eq

private def box17503_10_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram359_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram359_left : Option (Grid 11) := box17503_10_gram359_leftRows.map Grid.ofRows
private theorem box17503_10_gram359_left_eq : splitChild? row17503Orientation.signs box17503_10_gram359_run0 0 0 1 8 (162490318342379) false = box17503_10_gram359_left := by decide +kernel

private def box17503_10_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram359_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram359_right : Option (Grid 11) := box17503_10_gram359_rightRows.map Grid.ofRows
private theorem box17503_10_gram359_right_eq : splitChild? row17503Orientation.signs box17503_10_gram359_run0 0 0 1 8 (162490318342379) true = box17503_10_gram359_right := by decide +kernel

private def box17503_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram359_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a85187918487a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram360_run0 : Option (Grid 11) := box17503_10_gram360_run0Rows.map Grid.ofRows
private theorem box17503_10_gram360_run0_eq : (box17503_10_gram359_left.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a85187918487a384a1a3819381a0818031)) = box17503_10_gram360_run0 := by decide +kernel

private def box17503_10_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram360_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a8))).map Grid.toRows)
private def box17503_10_gram360_run8 : Option (Grid 11) := box17503_10_gram360_run8Rows.map Grid.ofRows
private theorem box17503_10_gram360_run8_eq : (box17503_10_gram360_run0.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a8)) = box17503_10_gram360_run8 := by decide +kernel

private def box17503_10_gram360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram360_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a1))).map Grid.toRows)
private def box17503_10_gram360_run16 : Option (Grid 11) := box17503_10_gram360_run16Rows.map Grid.ofRows
private theorem box17503_10_gram360_run16_eq : (box17503_10_gram360_run8.bind (run row17503Orientation.signs 8 0x905292a1a251502121a0a98021a99276908497a172a1)) = box17503_10_gram360_run16 := by decide +kernel

private def box17503_10_gram360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram360_run16.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_10_gram360_run24 : Option (Grid 11) := box17503_10_gram360_run24Rows.map Grid.ofRows
private theorem box17503_10_gram360_run24_eq : (box17503_10_gram360_run16.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_10_gram360_run24 := by decide +kernel

private theorem box17503_10_gram360_run : box17503_10_gram359_left.bind (run row17503Orientation.signs 27 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a85187918487a384a1a3819381a0818031) = box17503_10_gram360_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a85187918487a384a1a3819381a0818031 box17503_10_gram360_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a8 box17503_10_gram360_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a251502121a0a98021a99276908497a172a1 box17503_10_gram360_run16_eq (box17503_10_gram360_run24_eq)))

def box17503_10_gram360 : Tree 11 := .close 27 0x905292a1a251502121a0a98021a99276908497a172a190a1a9814081a2519031215051a850a85187918487a384a1a3819381a0818031
private theorem box17503_10_gram360_checked : box17503_10_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram359_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram360_run (by decide +kernel)

private def box17503_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram359_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512091a850a884a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram361_run0 : Option (Grid 11) := box17503_10_gram361_run0Rows.map Grid.ofRows
private theorem box17503_10_gram361_run0_eq : (box17503_10_gram359_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512091a850a884a140a1a0818031)) = box17503_10_gram361_run0 := by decide +kernel

private def box17503_10_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram361_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041))).map Grid.toRows)
private def box17503_10_gram361_run8 : Option (Grid 11) := box17503_10_gram361_run8Rows.map Grid.ofRows
private theorem box17503_10_gram361_run8_eq : (box17503_10_gram361_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041)) = box17503_10_gram361_run8 := by decide +kernel

private def box17503_10_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram361_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a1))).map Grid.toRows)
private def box17503_10_gram361_run16 : Option (Grid 11) := box17503_10_gram361_run16Rows.map Grid.ofRows
private theorem box17503_10_gram361_run16_eq : (box17503_10_gram361_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592a1a251725182a021a097a1)) = box17503_10_gram361_run16 := by decide +kernel

private def box17503_10_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram361_run16.bind (run row17503Orientation.signs 3 0x21a921a77296))).map Grid.toRows)
private def box17503_10_gram361_run24 : Option (Grid 11) := box17503_10_gram361_run24Rows.map Grid.ofRows
private theorem box17503_10_gram361_run24_eq : (box17503_10_gram361_run16.bind (run row17503Orientation.signs 3 0x21a921a77296)) = box17503_10_gram361_run24 := by decide +kernel

private theorem box17503_10_gram361_run : box17503_10_gram359_right.bind (run row17503Orientation.signs 27 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512091a850a884a140a1a0818031) = box17503_10_gram361_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512091a850a884a140a1a0818031 box17503_10_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a9419041 box17503_10_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a921a772969276a28592a1a251725182a021a097a1 box17503_10_gram361_run16_eq (box17503_10_gram361_run24_eq)))

def box17503_10_gram361 : Tree 11 := .close 27 0x21a921a772969276a28592a1a251725182a021a097a175a1a251a98051a8908490a1a941904121a0512091a850a884a140a1a0818031
private theorem box17503_10_gram361_checked : box17503_10_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram359_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram361_run (by decide +kernel)

def box17503_10_gram359 : Tree 11 := .split 5 0x75a1a03175a851a8a381 1 8 (162490318342379) box17503_10_gram360 box17503_10_gram361
private theorem box17503_10_gram359_checked : box17503_10_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram355_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram359_run box17503_10_gram359_left_eq box17503_10_gram359_right_eq box17503_10_gram360_checked box17503_10_gram361_checked

def box17503_10_gram355 : Tree 11 := .split 0 0x0 8 10 (-136319630653018) box17503_10_gram356 box17503_10_gram359
private theorem box17503_10_gram355_checked : box17503_10_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram354_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram355_run box17503_10_gram355_left_eq box17503_10_gram355_right_eq box17503_10_gram356_checked box17503_10_gram359_checked

private def box17503_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram354_right.bind (run row17503Orientation.signs 3 0x75a891a451a4))).map Grid.toRows)
private def box17503_10_gram362_run0 : Option (Grid 11) := box17503_10_gram362_run0Rows.map Grid.ofRows
private theorem box17503_10_gram362_run0_eq : (box17503_10_gram354_right.bind (run row17503Orientation.signs 3 0x75a891a451a4)) = box17503_10_gram362_run0 := by decide +kernel

private theorem box17503_10_gram362_run : box17503_10_gram354_right.bind (run row17503Orientation.signs 3 0x75a891a451a4) = box17503_10_gram362_run0 :=
  box17503_10_gram362_run0_eq

private def box17503_10_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram362_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram362_left : Option (Grid 11) := box17503_10_gram362_leftRows.map Grid.ofRows
private theorem box17503_10_gram362_left_eq : splitChild? row17503Orientation.signs box17503_10_gram362_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram362_left := by decide +kernel

private def box17503_10_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram362_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram362_right : Option (Grid 11) := box17503_10_gram362_rightRows.map Grid.ofRows
private theorem box17503_10_gram362_right_eq : splitChild? row17503Orientation.signs box17503_10_gram362_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram362_right := by decide +kernel

private def box17503_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram362_left.bind (run row17503Orientation.signs 8 0xa941904191a882a5a28584a140a1a081))).map Grid.toRows)
private def box17503_10_gram363_run0 : Option (Grid 11) := box17503_10_gram363_run0Rows.map Grid.ofRows
private theorem box17503_10_gram363_run0_eq : (box17503_10_gram362_left.bind (run row17503Orientation.signs 8 0xa941904191a882a5a28584a140a1a081)) = box17503_10_gram363_run0 := by decide +kernel

private theorem box17503_10_gram363_run : box17503_10_gram362_left.bind (run row17503Orientation.signs 8 0xa941904191a882a5a28584a140a1a081) = box17503_10_gram363_run0 :=
  box17503_10_gram363_run0_eq

private def box17503_10_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram363_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram363_left : Option (Grid 11) := box17503_10_gram363_leftRows.map Grid.ofRows
private theorem box17503_10_gram363_left_eq : splitChild? row17503Orientation.signs box17503_10_gram363_run0 0 0 1 8 (162490318342379) false = box17503_10_gram363_left := by decide +kernel

private def box17503_10_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram363_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram363_right : Option (Grid 11) := box17503_10_gram363_rightRows.map Grid.ofRows
private theorem box17503_10_gram363_right_eq : splitChild? row17503Orientation.signs box17503_10_gram363_run0 0 0 1 8 (162490318342379) true = box17503_10_gram363_right := by decide +kernel

private def box17503_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram363_left.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a897a190a1a081a031718387a1a3818031))).map Grid.toRows)
private def box17503_10_gram364_run0 : Option (Grid 11) := box17503_10_gram364_run0Rows.map Grid.ofRows
private theorem box17503_10_gram364_run0_eq : (box17503_10_gram363_left.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a897a190a1a081a031718387a1a3818031)) = box17503_10_gram364_run0 := by decide +kernel

private def box17503_10_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram364_run0.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a8))).map Grid.toRows)
private def box17503_10_gram364_run8 : Option (Grid 11) := box17503_10_gram364_run8Rows.map Grid.ofRows
private theorem box17503_10_gram364_run8_eq : (box17503_10_gram364_run0.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a8)) = box17503_10_gram364_run8 := by decide +kernel

private def box17503_10_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram364_run8.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a5))).map Grid.toRows)
private def box17503_10_gram364_run16 : Option (Grid 11) := box17503_10_gram364_run16Rows.map Grid.ofRows
private theorem box17503_10_gram364_run16_eq : (box17503_10_gram364_run8.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a5)) = box17503_10_gram364_run16 := by decide +kernel

private def box17503_10_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram364_run16.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a87296))).map Grid.toRows)
private def box17503_10_gram364_run24 : Option (Grid 11) := box17503_10_gram364_run24Rows.map Grid.ofRows
private theorem box17503_10_gram364_run24_eq : (box17503_10_gram364_run16.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a87296)) = box17503_10_gram364_run24 := by decide +kernel

private def box17503_10_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram364_run24.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a1))).map Grid.toRows)
private def box17503_10_gram364_run32 : Option (Grid 11) := box17503_10_gram364_run32Rows.map Grid.ofRows
private theorem box17503_10_gram364_run32_eq : (box17503_10_gram364_run24.bind (run row17503Orientation.signs 8 0xa290a21021a99276a28590a2905297a1)) = box17503_10_gram364_run32 := by decide +kernel

private theorem box17503_10_gram364_run : box17503_10_gram363_left.bind (run row17503Orientation.signs 40 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a897a190a1a081a031718387a1a3818031) = box17503_10_gram364_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a897a190a1a081a031718387a1a3818031 box17503_10_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a8 box17503_10_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a5 box17503_10_gram364_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a87296 box17503_10_gram364_run24_eq (box17503_10_gram364_run32_eq))))

def box17503_10_gram364 : Tree 11 := .close 40 0xa290a21021a99276a28590a2905297a192a1a251725182312130321032a872969276a285718392a17251823121a087a575a1a251321051a8908121a0512050a897a190a1a081a031718387a1a3818031
private theorem box17503_10_gram364_checked : box17503_10_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram364_run (by decide +kernel)

private def box17503_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram363_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a87483718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram365_run0 : Option (Grid 11) := box17503_10_gram365_run0Rows.map Grid.ofRows
private theorem box17503_10_gram365_run0_eq : (box17503_10_gram363_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a87483718387a184a140a1a3814381a08184318031)) = box17503_10_gram365_run0 := by decide +kernel

private def box17503_10_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a874837183))).map Grid.toRows)
private def box17503_10_gram365_run8 : Option (Grid 11) := box17503_10_gram365_run8Rows.map Grid.ofRows
private theorem box17503_10_gram365_run8_eq : (box17503_10_gram365_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a874837183)) = box17503_10_gram365_run8 := by decide +kernel

private def box17503_10_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a1))).map Grid.toRows)
private def box17503_10_gram365_run16 : Option (Grid 11) := box17503_10_gram365_run16Rows.map Grid.ofRows
private theorem box17503_10_gram365_run16_eq : (box17503_10_gram365_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a1)) = box17503_10_gram365_run16 := by decide +kernel

private def box17503_10_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341))).map Grid.toRows)
private def box17503_10_gram365_run24 : Option (Grid 11) := box17503_10_gram365_run24Rows.map Grid.ofRows
private theorem box17503_10_gram365_run24_eq : (box17503_10_gram365_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341)) = box17503_10_gram365_run24 := by decide +kernel

private def box17503_10_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198))).map Grid.toRows)
private def box17503_10_gram365_run32 : Option (Grid 11) := box17503_10_gram365_run32Rows.map Grid.ofRows
private theorem box17503_10_gram365_run32_eq : (box17503_10_gram365_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198)) = box17503_10_gram365_run32 := by decide +kernel

private def box17503_10_gram365_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run32.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1))).map Grid.toRows)
private def box17503_10_gram365_run40 : Option (Grid 11) := box17503_10_gram365_run40Rows.map Grid.ofRows
private theorem box17503_10_gram365_run40_eq : (box17503_10_gram365_run32.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1)) = box17503_10_gram365_run40 := by decide +kernel

private def box17503_10_gram365_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run40.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a0))).map Grid.toRows)
private def box17503_10_gram365_run48 : Option (Grid 11) := box17503_10_gram365_run48Rows.map Grid.ofRows
private theorem box17503_10_gram365_run48_eq : (box17503_10_gram365_run40.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a0)) = box17503_10_gram365_run48 := by decide +kernel

private def box17503_10_gram365_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run48.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a2858243))).map Grid.toRows)
private def box17503_10_gram365_run56 : Option (Grid 11) := box17503_10_gram365_run56Rows.map Grid.ofRows
private theorem box17503_10_gram365_run56_eq : (box17503_10_gram365_run48.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a2717296a2858243)) = box17503_10_gram365_run56 := by decide +kernel

private def box17503_10_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram365_run56.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_10_gram365_run64 : Option (Grid 11) := box17503_10_gram365_run64Rows.map Grid.ofRows
private theorem box17503_10_gram365_run64_eq : (box17503_10_gram365_run56.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_10_gram365_run64 := by decide +kernel

private theorem box17503_10_gram365_run : box17503_10_gram363_right.bind (run row17503Orientation.signs 66 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a87483718387a184a140a1a3814381a08184318031) = box17503_10_gram365_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a87483718387a184a140a1a3814381a08184318031 box17503_10_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a874837183 box17503_10_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a1 box17503_10_gram365_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341 box17503_10_gram365_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198 box17503_10_gram365_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1 box17503_10_gram365_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a0 box17503_10_gram365_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a8927682a572a1a2717296a2858243 box17503_10_gram365_run56_eq (box17503_10_gram365_run64_eq))))))))

def box17503_10_gram365 : Tree 11 := .close 66 0x321021a932a8927682a572a1a2717296a285824392a121a04280a285824342a1425121a04276a2857251823121a03210729692a1a25121a05198954375a154a1a2515198954354a121a053a85198954354a1a341a0414031519864a7954397a174a154a193814381a94153a891a851a87483718387a184a140a1a3814381a08184318031
private theorem box17503_10_gram365_checked : box17503_10_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram363_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram365_run (by decide +kernel)

def box17503_10_gram363 : Tree 11 := .split 8 0xa941904191a882a5a28584a140a1a081 1 8 (162490318342379) box17503_10_gram364 box17503_10_gram365
private theorem box17503_10_gram363_checked : box17503_10_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram362_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram363_run box17503_10_gram363_left_eq box17503_10_gram363_right_eq box17503_10_gram364_checked box17503_10_gram365_checked

private def box17503_10_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram362_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1))).map Grid.toRows)
private def box17503_10_gram366_run0 : Option (Grid 11) := box17503_10_gram366_run0Rows.map Grid.ofRows
private theorem box17503_10_gram366_run0_eq : (box17503_10_gram362_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1)) = box17503_10_gram366_run0 := by decide +kernel

private theorem box17503_10_gram366_run : box17503_10_gram362_right.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a884a1) = box17503_10_gram366_run0 :=
  box17503_10_gram366_run0_eq

private def box17503_10_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram366_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram366_left : Option (Grid 11) := box17503_10_gram366_leftRows.map Grid.ofRows
private theorem box17503_10_gram366_left_eq : splitChild? row17503Orientation.signs box17503_10_gram366_run0 0 0 1 8 (162490318342379) false = box17503_10_gram366_left := by decide +kernel

private def box17503_10_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram366_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram366_right : Option (Grid 11) := box17503_10_gram366_rightRows.map Grid.ofRows
private theorem box17503_10_gram366_right_eq : splitChild? row17503Orientation.signs box17503_10_gram366_run0 0 0 1 8 (162490318342379) true = box17503_10_gram366_right := by decide +kernel

private def box17503_10_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram366_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a0512050a89184908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram367_run0 : Option (Grid 11) := box17503_10_gram367_run0Rows.map Grid.ofRows
private theorem box17503_10_gram367_run0_eq : (box17503_10_gram366_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a0512050a89184908484a190a140a1a0818031)) = box17503_10_gram367_run0 := by decide +kernel

private def box17503_10_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram367_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a05120))).map Grid.toRows)
private def box17503_10_gram367_run8 : Option (Grid 11) := box17503_10_gram367_run8Rows.map Grid.ofRows
private theorem box17503_10_gram367_run8_eq : (box17503_10_gram367_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a05120)) = box17503_10_gram367_run8 := by decide +kernel

private def box17503_10_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram367_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1))).map Grid.toRows)
private def box17503_10_gram367_run16 : Option (Grid 11) := box17503_10_gram367_run16Rows.map Grid.ofRows
private theorem box17503_10_gram367_run16_eq : (box17503_10_gram367_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1)) = box17503_10_gram367_run16 := by decide +kernel

private theorem box17503_10_gram367_run : box17503_10_gram366_left.bind (run row17503Orientation.signs 24 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a0512050a89184908484a190a140a1a0818031) = box17503_10_gram367_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a0512050a89184908484a190a140a1a0818031 box17503_10_gram367_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a05120 box17503_10_gram367_run8_eq (box17503_10_gram367_run16_eq))

def box17503_10_gram367 : Tree 11 := .close 24 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a28582a0512050a89184908484a190a140a1a0818031
private theorem box17503_10_gram367_checked : box17503_10_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram366_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram367_run (by decide +kernel)

private def box17503_10_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram366_right.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a041403153a891a851a884a1a381438184318031))).map Grid.toRows)
private def box17503_10_gram368_run0 : Option (Grid 11) := box17503_10_gram368_run0Rows.map Grid.ofRows
private theorem box17503_10_gram368_run0_eq : (box17503_10_gram366_right.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a041403153a891a851a884a1a381438184318031)) = box17503_10_gram368_run0 := by decide +kernel

private def box17503_10_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run0.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a0414031))).map Grid.toRows)
private def box17503_10_gram368_run8 : Option (Grid 11) := box17503_10_gram368_run8Rows.map Grid.ofRows
private theorem box17503_10_gram368_run8_eq : (box17503_10_gram368_run0.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a0414031)) = box17503_10_gram368_run8 := by decide +kernel

private def box17503_10_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run8.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a8))).map Grid.toRows)
private def box17503_10_gram368_run16 : Option (Grid 11) := box17503_10_gram368_run16Rows.map Grid.ofRows
private theorem box17503_10_gram368_run16_eq : (box17503_10_gram368_run8.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a8)) = box17503_10_gram368_run16 := by decide +kernel

private def box17503_10_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run16.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a85198))).map Grid.toRows)
private def box17503_10_gram368_run24 : Option (Grid 11) := box17503_10_gram368_run24Rows.map Grid.ofRows
private theorem box17503_10_gram368_run24_eq : (box17503_10_gram368_run16.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a85198)) = box17503_10_gram368_run24 := by decide +kernel

private def box17503_10_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run24.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a0))).map Grid.toRows)
private def box17503_10_gram368_run32 : Option (Grid 11) := box17503_10_gram368_run32Rows.map Grid.ofRows
private theorem box17503_10_gram368_run32_eq : (box17503_10_gram368_run24.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a0)) = box17503_10_gram368_run32 := by decide +kernel

private def box17503_10_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run32.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276))).map Grid.toRows)
private def box17503_10_gram368_run40 : Option (Grid 11) := box17503_10_gram368_run40Rows.map Grid.ofRows
private theorem box17503_10_gram368_run40_eq : (box17503_10_gram368_run32.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276)) = box17503_10_gram368_run40 := by decide +kernel

private def box17503_10_gram368_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run40.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285))).map Grid.toRows)
private def box17503_10_gram368_run48 : Option (Grid 11) := box17503_10_gram368_run48Rows.map Grid.ofRows
private theorem box17503_10_gram368_run48_eq : (box17503_10_gram368_run40.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285)) = box17503_10_gram368_run48 := by decide +kernel

private def box17503_10_gram368_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run48.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251))).map Grid.toRows)
private def box17503_10_gram368_run56 : Option (Grid 11) := box17503_10_gram368_run56Rows.map Grid.ofRows
private theorem box17503_10_gram368_run56_eq : (box17503_10_gram368_run48.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251)) = box17503_10_gram368_run56 := by decide +kernel

private def box17503_10_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run56.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251))).map Grid.toRows)
private def box17503_10_gram368_run64 : Option (Grid 11) := box17503_10_gram368_run64Rows.map Grid.ofRows
private theorem box17503_10_gram368_run64_eq : (box17503_10_gram368_run56.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251)) = box17503_10_gram368_run64 := by decide +kernel

private def box17503_10_gram368_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run64.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941))).map Grid.toRows)
private def box17503_10_gram368_run72 : Option (Grid 11) := box17503_10_gram368_run72Rows.map Grid.ofRows
private theorem box17503_10_gram368_run72_eq : (box17503_10_gram368_run64.bind (run row17503Orientation.signs 8 0xa4212130321021a932a89276427682a5a285a271a941)) = box17503_10_gram368_run72 := by decide +kernel

private def box17503_10_gram368_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram368_run72.bind (run row17503Orientation.signs 3 0xa42121303210))).map Grid.toRows)
private def box17503_10_gram368_run80 : Option (Grid 11) := box17503_10_gram368_run80Rows.map Grid.ofRows
private theorem box17503_10_gram368_run80_eq : (box17503_10_gram368_run72.bind (run row17503Orientation.signs 3 0xa42121303210)) = box17503_10_gram368_run80 := by decide +kernel

private theorem box17503_10_gram368_run : box17503_10_gram366_right.bind (run row17503Orientation.signs 83 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a041403153a891a851a884a1a381438184318031) = box17503_10_gram368_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a041403153a891a851a884a1a381438184318031 box17503_10_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 67 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a0414031 box17503_10_gram368_run8_eq (run_from_eq row17503Orientation.signs 8 59 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a8 box17503_10_gram368_run16_eq (run_from_eq row17503Orientation.signs 8 51 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a85198 box17503_10_gram368_run24_eq (run_from_eq row17503Orientation.signs 8 43 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a0 box17503_10_gram368_run32_eq (run_from_eq row17503Orientation.signs 8 35 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276 box17503_10_gram368_run40_eq (run_from_eq row17503Orientation.signs 8 27 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285 box17503_10_gram368_run48_eq (run_from_eq row17503Orientation.signs 8 19 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251 box17503_10_gram368_run56_eq (run_from_eq row17503Orientation.signs 8 11 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251 box17503_10_gram368_run64_eq (run_from_eq row17503Orientation.signs 8 3 0xa4212130321021a932a89276427682a5a285a271a941 box17503_10_gram368_run72_eq (box17503_10_gram368_run80_eq))))))))))

def box17503_10_gram368 : Tree 11 := .close 83 0xa4212130321021a932a89276427682a5a285a271a941823132106497729691a2976292a17251a94121a072969276a28591a292a17251a941823121a09180321032a89276a285905292a17251823121a0321032a89276a2857251823121a03210a251425121a082a5954375a174a154a1a25151a851987453954375a154a1908121a0512050a897a190a193814381a081a941a041403153a891a851a884a1a381438184318031
private theorem box17503_10_gram368_checked : box17503_10_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram366_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram368_run (by decide +kernel)

def box17503_10_gram366 : Tree 11 := .split 8 0xa0414031908393814381a94191a884a1 1 8 (162490318342379) box17503_10_gram367 box17503_10_gram368
private theorem box17503_10_gram366_checked : box17503_10_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram362_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram366_run box17503_10_gram366_left_eq box17503_10_gram366_right_eq box17503_10_gram367_checked box17503_10_gram368_checked

def box17503_10_gram362 : Tree 11 := .split 3 0x75a891a451a4 8 10 (-136319630653018) box17503_10_gram363 box17503_10_gram366
private theorem box17503_10_gram362_checked : box17503_10_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram354_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram362_run box17503_10_gram362_left_eq box17503_10_gram362_right_eq box17503_10_gram363_checked box17503_10_gram366_checked

def box17503_10_gram354 : Tree 11 := .split 1 0x8031 1 10 (86218335450390) box17503_10_gram355 box17503_10_gram362
private theorem box17503_10_gram354_checked : box17503_10_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram353_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram354_run box17503_10_gram354_left_eq box17503_10_gram354_right_eq box17503_10_gram355_checked box17503_10_gram362_checked

private def box17503_10_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram353_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_10_gram369_run0 : Option (Grid 11) := box17503_10_gram369_run0Rows.map Grid.ofRows
private theorem box17503_10_gram369_run0_eq : (box17503_10_gram353_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_10_gram369_run0 := by decide +kernel

private theorem box17503_10_gram369_run : box17503_10_gram353_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_10_gram369_run0 :=
  box17503_10_gram369_run0_eq

private def box17503_10_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram369_run0 0 0 1 10 (86218335450390) false).map Grid.toRows)
private def box17503_10_gram369_left : Option (Grid 11) := box17503_10_gram369_leftRows.map Grid.ofRows
private theorem box17503_10_gram369_left_eq : splitChild? row17503Orientation.signs box17503_10_gram369_run0 0 0 1 10 (86218335450390) false = box17503_10_gram369_left := by decide +kernel

private def box17503_10_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram369_run0 0 0 1 10 (86218335450390) true).map Grid.toRows)
private def box17503_10_gram369_right : Option (Grid 11) := box17503_10_gram369_rightRows.map Grid.ofRows
private theorem box17503_10_gram369_right_eq : splitChild? row17503Orientation.signs box17503_10_gram369_run0 0 0 1 10 (86218335450390) true = box17503_10_gram369_right := by decide +kernel

private def box17503_10_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram369_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_10_gram370_run0 : Option (Grid 11) := box17503_10_gram370_run0Rows.map Grid.ofRows
private theorem box17503_10_gram370_run0_eq : (box17503_10_gram369_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_10_gram370_run0 := by decide +kernel

private theorem box17503_10_gram370_run : box17503_10_gram369_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_10_gram370_run0 :=
  box17503_10_gram370_run0_eq

private def box17503_10_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram370_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram370_left : Option (Grid 11) := box17503_10_gram370_leftRows.map Grid.ofRows
private theorem box17503_10_gram370_left_eq : splitChild? row17503Orientation.signs box17503_10_gram370_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram370_left := by decide +kernel

private def box17503_10_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram370_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram370_right : Option (Grid 11) := box17503_10_gram370_rightRows.map Grid.ofRows
private theorem box17503_10_gram370_right_eq : splitChild? row17503Orientation.signs box17503_10_gram370_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram370_right := by decide +kernel

private def box17503_10_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram370_left.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081))).map Grid.toRows)
private def box17503_10_gram371_run0 : Option (Grid 11) := box17503_10_gram371_run0Rows.map Grid.ofRows
private theorem box17503_10_gram371_run0_eq : (box17503_10_gram370_left.bind (run row17503Orientation.signs 8 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081)) = box17503_10_gram371_run0 := by decide +kernel

private def box17503_10_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram371_run0.bind (run row17503Orientation.signs 5 0x3210729692a121a0a041))).map Grid.toRows)
private def box17503_10_gram371_run8 : Option (Grid 11) := box17503_10_gram371_run8Rows.map Grid.ofRows
private theorem box17503_10_gram371_run8_eq : (box17503_10_gram371_run0.bind (run row17503Orientation.signs 5 0x3210729692a121a0a041)) = box17503_10_gram371_run8 := by decide +kernel

private theorem box17503_10_gram371_run : box17503_10_gram370_left.bind (run row17503Orientation.signs 13 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081) = box17503_10_gram371_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081 box17503_10_gram371_run0_eq (box17503_10_gram371_run8_eq)

private def box17503_10_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram371_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram371_left : Option (Grid 11) := box17503_10_gram371_leftRows.map Grid.ofRows
private theorem box17503_10_gram371_left_eq : splitChild? row17503Orientation.signs box17503_10_gram371_run8 0 0 1 8 (186794272551659) false = box17503_10_gram371_left := by decide +kernel

private def box17503_10_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram371_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram371_right : Option (Grid 11) := box17503_10_gram371_rightRows.map Grid.ofRows
private theorem box17503_10_gram371_right_eq : splitChild? row17503Orientation.signs box17503_10_gram371_run8 0 0 1 8 (186794272551659) true = box17503_10_gram371_right := by decide +kernel

private def box17503_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram371_left.bind (run row17503Orientation.signs 8 0xa2515120a21021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031))).map Grid.toRows)
private def box17503_10_gram372_run0 : Option (Grid 11) := box17503_10_gram372_run0Rows.map Grid.ofRows
private theorem box17503_10_gram372_run0_eq : (box17503_10_gram371_left.bind (run row17503Orientation.signs 8 0xa2515120a21021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031)) = box17503_10_gram372_run0 := by decide +kernel

private def box17503_10_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram372_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a950a821a772969276a28592a172a1a0418231))).map Grid.toRows)
private def box17503_10_gram372_run8 : Option (Grid 11) := box17503_10_gram372_run8Rows.map Grid.ofRows
private theorem box17503_10_gram372_run8_eq : (box17503_10_gram372_run0.bind (run row17503Orientation.signs 8 0xa2515120a21021a950a821a772969276a28592a172a1a0418231)) = box17503_10_gram372_run8 := by decide +kernel

private def box17503_10_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram372_run8.bind (run row17503Orientation.signs 5 0xa2515120a21021a950a8))).map Grid.toRows)
private def box17503_10_gram372_run16 : Option (Grid 11) := box17503_10_gram372_run16Rows.map Grid.ofRows
private theorem box17503_10_gram372_run16_eq : (box17503_10_gram372_run8.bind (run row17503Orientation.signs 5 0xa2515120a21021a950a8)) = box17503_10_gram372_run16 := by decide +kernel

private theorem box17503_10_gram372_run : box17503_10_gram371_left.bind (run row17503Orientation.signs 21 0xa2515120a21021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031) = box17503_10_gram372_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa2515120a21021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031 box17503_10_gram372_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa2515120a21021a950a821a772969276a28592a172a1a0418231 box17503_10_gram372_run8_eq (box17503_10_gram372_run16_eq))

def box17503_10_gram372 : Tree 11 := .close 21 0xa2515120a21021a950a821a772969276a28592a172a1a0418231403121a051a8a2854381a08182318031
private theorem box17503_10_gram372_checked : box17503_10_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram371_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram372_run (by decide +kernel)

private def box17503_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram371_right.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184a08484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram373_run0 : Option (Grid 11) := box17503_10_gram373_run0Rows.map Grid.ofRows
private theorem box17503_10_gram373_run0_eq : (box17503_10_gram371_right.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184a08484a140a1a3814381a08184318031)) = box17503_10_gram373_run0 := by decide +kernel

private def box17503_10_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram373_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184))).map Grid.toRows)
private def box17503_10_gram373_run8 : Option (Grid 11) := box17503_10_gram373_run8Rows.map Grid.ofRows
private theorem box17503_10_gram373_run8_eq : (box17503_10_gram373_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184)) = box17503_10_gram373_run8 := by decide +kernel

private def box17503_10_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram373_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a941))).map Grid.toRows)
private def box17503_10_gram373_run16 : Option (Grid 11) := box17503_10_gram373_run16Rows.map Grid.ofRows
private theorem box17503_10_gram373_run16_eq : (box17503_10_gram373_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637295a154a192a172a14381a2513251a941)) = box17503_10_gram373_run16 := by decide +kernel

private def box17503_10_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram373_run16.bind (run row17503Orientation.signs 5 0x21766194645365926372))).map Grid.toRows)
private def box17503_10_gram373_run24 : Option (Grid 11) := box17503_10_gram373_run24Rows.map Grid.ofRows
private theorem box17503_10_gram373_run24_eq : (box17503_10_gram373_run16.bind (run row17503Orientation.signs 5 0x21766194645365926372)) = box17503_10_gram373_run24 := by decide +kernel

private theorem box17503_10_gram373_run : box17503_10_gram371_right.bind (run row17503Orientation.signs 29 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184a08484a140a1a3814381a08184318031) = box17503_10_gram373_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184a08484a140a1a3814381a08184318031 box17503_10_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184 box17503_10_gram373_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619464536592637295a154a192a172a14381a2513251a941 box17503_10_gram373_run16_eq (box17503_10_gram373_run24_eq)))

def box17503_10_gram373 : Tree 11 := .close 29 0x2176619464536592637295a154a192a172a14381a2513251a94121a05120a21053a851a850a8a3849184a08484a140a1a3814381a08184318031
private theorem box17503_10_gram373_checked : box17503_10_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram371_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram373_run (by decide +kernel)

def box17503_10_gram371 : Tree 11 := .split 13 0x3210729692a121a0a041403197a14381a94191a8a28584a1a081 1 8 (186794272551659) box17503_10_gram372 box17503_10_gram373
private theorem box17503_10_gram371_checked : box17503_10_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram370_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram371_run box17503_10_gram371_left_eq box17503_10_gram371_right_eq box17503_10_gram372_checked box17503_10_gram373_checked

private def box17503_10_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram370_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_10_gram374_run0 : Option (Grid 11) := box17503_10_gram374_run0Rows.map Grid.ofRows
private theorem box17503_10_gram374_run0_eq : (box17503_10_gram370_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_10_gram374_run0 := by decide +kernel

private theorem box17503_10_gram374_run : box17503_10_gram370_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_10_gram374_run0 :=
  box17503_10_gram374_run0_eq

private def box17503_10_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram374_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram374_left : Option (Grid 11) := box17503_10_gram374_leftRows.map Grid.ofRows
private theorem box17503_10_gram374_left_eq : splitChild? row17503Orientation.signs box17503_10_gram374_run0 0 0 1 8 (186794272551659) false = box17503_10_gram374_left := by decide +kernel

private def box17503_10_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram374_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram374_right : Option (Grid 11) := box17503_10_gram374_rightRows.map Grid.ofRows
private theorem box17503_10_gram374_right_eq : splitChild? row17503Orientation.signs box17503_10_gram374_run0 0 0 1 8 (186794272551659) true = box17503_10_gram374_right := by decide +kernel

private def box17503_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram374_left.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a14381512053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram375_run0 : Option (Grid 11) := box17503_10_gram375_run0Rows.map Grid.ofRows
private theorem box17503_10_gram375_run0_eq : (box17503_10_gram374_left.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a14381512053a851a850a884a1a3819381a0818031)) = box17503_10_gram375_run0 := by decide +kernel

private def box17503_10_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram375_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a143815120))).map Grid.toRows)
private def box17503_10_gram375_run8 : Option (Grid 11) := box17503_10_gram375_run8Rows.map Grid.ofRows
private theorem box17503_10_gram375_run8_eq : (box17503_10_gram375_run0.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a143815120)) = box17503_10_gram375_run8 := by decide +kernel

private def box17503_10_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram375_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a851989543))).map Grid.toRows)
private def box17503_10_gram375_run16 : Option (Grid 11) := box17503_10_gram375_run16Rows.map Grid.ofRows
private theorem box17503_10_gram375_run16_eq : (box17503_10_gram375_run8.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a851989543)) = box17503_10_gram375_run16 := by decide +kernel

private def box17503_10_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram375_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0))).map Grid.toRows)
private def box17503_10_gram375_run24 : Option (Grid 11) := box17503_10_gram375_run24Rows.map Grid.ofRows
private theorem box17503_10_gram375_run24_eq : (box17503_10_gram375_run16.bind (run row17503Orientation.signs 8 0x9352953292a1a251532121a05120a210321021a99276a251725121a0)) = box17503_10_gram375_run24 := by decide +kernel

private def box17503_10_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram375_run24.bind (run row17503Orientation.signs 6 0x9352953292a1a251532121a0))).map Grid.toRows)
private def box17503_10_gram375_run32 : Option (Grid 11) := box17503_10_gram375_run32Rows.map Grid.ofRows
private theorem box17503_10_gram375_run32_eq : (box17503_10_gram375_run24.bind (run row17503Orientation.signs 6 0x9352953292a1a251532121a0)) = box17503_10_gram375_run32 := by decide +kernel

private theorem box17503_10_gram375_run : box17503_10_gram374_left.bind (run row17503Orientation.signs 38 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a14381512053a851a850a884a1a3819381a0818031) = box17503_10_gram375_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a14381512053a851a850a884a1a3819381a0818031 box17503_10_gram375_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a143815120 box17503_10_gram375_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a851989543 box17503_10_gram375_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x9352953292a1a251532121a05120a210321021a99276a251725121a0 box17503_10_gram375_run24_eq (box17503_10_gram375_run32_eq))))

def box17503_10_gram375 : Tree 11 := .close 38 0x9352953292a1a251532121a05120a210321021a99276a251725121a0954375a154a1a25121a051a85198954354a1a04140315198954354a14381512053a851a850a884a1a3819381a0818031
private theorem box17503_10_gram375_checked : box17503_10_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram374_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram375_run (by decide +kernel)

private def box17503_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram374_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031))).map Grid.toRows)
private def box17503_10_gram376_run0 : Option (Grid 11) := box17503_10_gram376_run0Rows.map Grid.ofRows
private theorem box17503_10_gram376_run0_eq : (box17503_10_gram374_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031)) = box17503_10_gram376_run0 := by decide +kernel

private def box17503_10_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram376_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a8))).map Grid.toRows)
private def box17503_10_gram376_run8 : Option (Grid 11) := box17503_10_gram376_run8Rows.map Grid.ofRows
private theorem box17503_10_gram376_run8_eq : (box17503_10_gram376_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a8)) = box17503_10_gram376_run8 := by decide +kernel

private def box17503_10_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram376_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251))).map Grid.toRows)
private def box17503_10_gram376_run16 : Option (Grid 11) := box17503_10_gram376_run16Rows.map Grid.ofRows
private theorem box17503_10_gram376_run16_eq : (box17503_10_gram376_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251)) = box17503_10_gram376_run16 := by decide +kernel

private def box17503_10_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram376_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a03210))).map Grid.toRows)
private def box17503_10_gram376_run24 : Option (Grid 11) := box17503_10_gram376_run24Rows.map Grid.ofRows
private theorem box17503_10_gram376_run24_eq : (box17503_10_gram376_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a28592a172a1a271a251823121a03210)) = box17503_10_gram376_run24 := by decide +kernel

private def box17503_10_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram376_run24.bind (run row17503Orientation.signs 5 0x219821a77296927682a5))).map Grid.toRows)
private def box17503_10_gram376_run32 : Option (Grid 11) := box17503_10_gram376_run32Rows.map Grid.ofRows
private theorem box17503_10_gram376_run32_eq : (box17503_10_gram376_run24.bind (run row17503Orientation.signs 5 0x219821a77296927682a5)) = box17503_10_gram376_run32 := by decide +kernel

private theorem box17503_10_gram376_run : box17503_10_gram374_right.bind (run row17503Orientation.signs 37 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031) = box17503_10_gram376_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031 box17503_10_gram376_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a8 box17503_10_gram376_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251 box17503_10_gram376_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a77296927682a5a28592a172a1a271a251823121a03210 box17503_10_gram376_run24_eq (box17503_10_gram376_run32_eq))))

def box17503_10_gram376 : Tree 11 := .close 37 0x219821a77296927682a5a28592a172a1a271a251823121a0321051987296954397a154a192a14381a251a941a041403121a0512053a891a851a850a89384918484a14381a08184318031
private theorem box17503_10_gram376_checked : box17503_10_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram374_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram376_run (by decide +kernel)

def box17503_10_gram374 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (186794272551659) box17503_10_gram375 box17503_10_gram376
private theorem box17503_10_gram374_checked : box17503_10_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram370_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram374_run box17503_10_gram374_left_eq box17503_10_gram374_right_eq box17503_10_gram375_checked box17503_10_gram376_checked

def box17503_10_gram370 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-136319630653018) box17503_10_gram371 box17503_10_gram374
private theorem box17503_10_gram370_checked : box17503_10_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram369_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram370_run box17503_10_gram370_left_eq box17503_10_gram370_right_eq box17503_10_gram371_checked box17503_10_gram374_checked

private def box17503_10_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram369_right.bind (run row17503Orientation.signs 8 0x321021a0a310a0414031438191a451a484a1a081))).map Grid.toRows)
private def box17503_10_gram377_run0 : Option (Grid 11) := box17503_10_gram377_run0Rows.map Grid.ofRows
private theorem box17503_10_gram377_run0_eq : (box17503_10_gram369_right.bind (run row17503Orientation.signs 8 0x321021a0a310a0414031438191a451a484a1a081)) = box17503_10_gram377_run0 := by decide +kernel

private def box17503_10_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram377_run0.bind (run row17503Orientation.signs 2 0x321021a0))).map Grid.toRows)
private def box17503_10_gram377_run8 : Option (Grid 11) := box17503_10_gram377_run8Rows.map Grid.ofRows
private theorem box17503_10_gram377_run8_eq : (box17503_10_gram377_run0.bind (run row17503Orientation.signs 2 0x321021a0)) = box17503_10_gram377_run8 := by decide +kernel

private theorem box17503_10_gram377_run : box17503_10_gram369_right.bind (run row17503Orientation.signs 10 0x321021a0a310a0414031438191a451a484a1a081) = box17503_10_gram377_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321021a0a310a0414031438191a451a484a1a081 box17503_10_gram377_run0_eq (box17503_10_gram377_run8_eq)

private def box17503_10_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram377_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram377_left : Option (Grid 11) := box17503_10_gram377_leftRows.map Grid.ofRows
private theorem box17503_10_gram377_left_eq : splitChild? row17503Orientation.signs box17503_10_gram377_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram377_left := by decide +kernel

private def box17503_10_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram377_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram377_right : Option (Grid 11) := box17503_10_gram377_rightRows.map Grid.ofRows
private theorem box17503_10_gram377_right_eq : splitChild? row17503Orientation.signs box17503_10_gram377_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram377_right := by decide +kernel

private def box17503_10_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram377_left.bind (run row17503Orientation.signs 8 0x321021a0a041403182a54381a941a21091a8a28584a1a081))).map Grid.toRows)
private def box17503_10_gram378_run0 : Option (Grid 11) := box17503_10_gram378_run0Rows.map Grid.ofRows
private theorem box17503_10_gram378_run0_eq : (box17503_10_gram377_left.bind (run row17503Orientation.signs 8 0x321021a0a041403182a54381a941a21091a8a28584a1a081)) = box17503_10_gram378_run0 := by decide +kernel

private def box17503_10_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram378_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031))).map Grid.toRows)
private def box17503_10_gram378_run8 : Option (Grid 11) := box17503_10_gram378_run8Rows.map Grid.ofRows
private theorem box17503_10_gram378_run8_eq : (box17503_10_gram378_run0.bind (run row17503Orientation.signs 4 0x321021a0a0414031)) = box17503_10_gram378_run8 := by decide +kernel

private theorem box17503_10_gram378_run : box17503_10_gram377_left.bind (run row17503Orientation.signs 12 0x321021a0a041403182a54381a941a21091a8a28584a1a081) = box17503_10_gram378_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321021a0a041403182a54381a941a21091a8a28584a1a081 box17503_10_gram378_run0_eq (box17503_10_gram378_run8_eq)

private def box17503_10_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram378_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram378_left : Option (Grid 11) := box17503_10_gram378_leftRows.map Grid.ofRows
private theorem box17503_10_gram378_left_eq : splitChild? row17503Orientation.signs box17503_10_gram378_run8 0 0 1 8 (186794272551659) false = box17503_10_gram378_left := by decide +kernel

private def box17503_10_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram378_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram378_right : Option (Grid 11) := box17503_10_gram378_rightRows.map Grid.ofRows
private theorem box17503_10_gram378_right_eq : splitChild? row17503Orientation.signs box17503_10_gram378_run8 0 0 1 8 (186794272551659) true = box17503_10_gram378_right := by decide +kernel

private def box17503_10_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram378_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182312130a21032a8a285a384718387a184a1a3814381a08182318031))).map Grid.toRows)
private def box17503_10_gram379_run0 : Option (Grid 11) := box17503_10_gram379_run0Rows.map Grid.ofRows
private theorem box17503_10_gram379_run0_eq : (box17503_10_gram378_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182312130a21032a8a285a384718387a184a1a3814381a08182318031)) = box17503_10_gram379_run0 := by decide +kernel

private def box17503_10_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram379_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182312130a21032a8a285a384))).map Grid.toRows)
private def box17503_10_gram379_run8 : Option (Grid 11) := box17503_10_gram379_run8Rows.map Grid.ofRows
private theorem box17503_10_gram379_run8_eq : (box17503_10_gram379_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a182312130a21032a8a285a384)) = box17503_10_gram379_run8 := by decide +kernel

private def box17503_10_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram379_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1))).map Grid.toRows)
private def box17503_10_gram379_run16 : Option (Grid 11) := box17503_10_gram379_run16Rows.map Grid.ofRows
private theorem box17503_10_gram379_run16_eq : (box17503_10_gram379_run8.bind (run row17503Orientation.signs 5 0x21a772969276a28597a1)) = box17503_10_gram379_run16 := by decide +kernel

private theorem box17503_10_gram379_run : box17503_10_gram378_left.bind (run row17503Orientation.signs 21 0x21a772969276a28597a192a172a182312130a21032a8a285a384718387a184a1a3814381a08182318031) = box17503_10_gram379_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a772969276a28597a192a172a182312130a21032a8a285a384718387a184a1a3814381a08182318031 box17503_10_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a772969276a28597a192a172a182312130a21032a8a285a384 box17503_10_gram379_run8_eq (box17503_10_gram379_run16_eq))

def box17503_10_gram379 : Tree 11 := .close 21 0x21a772969276a28597a192a172a182312130a21032a8a285a384718387a184a1a3814381a08182318031
private theorem box17503_10_gram379_checked : box17503_10_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram379_run (by decide +kernel)

private def box17503_10_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram378_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_10_gram380_run0 : Option (Grid 11) := box17503_10_gram380_run0Rows.map Grid.ofRows
private theorem box17503_10_gram380_run0_eq : (box17503_10_gram378_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_10_gram380_run0 := by decide +kernel

private theorem box17503_10_gram380_run : box17503_10_gram378_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_10_gram380_run0 :=
  box17503_10_gram380_run0_eq

def box17503_10_gram380 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_10_gram380_checked : box17503_10_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram378_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram380_run (by decide +kernel)

def box17503_10_gram378 : Tree 11 := .split 12 0x321021a0a041403182a54381a941a21091a8a28584a1a081 1 8 (186794272551659) box17503_10_gram379 box17503_10_gram380
private theorem box17503_10_gram378_checked : box17503_10_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram377_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram378_run box17503_10_gram378_left_eq box17503_10_gram378_right_eq box17503_10_gram379_checked box17503_10_gram380_checked

private def box17503_10_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram377_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_10_gram381_run0 : Option (Grid 11) := box17503_10_gram381_run0Rows.map Grid.ofRows
private theorem box17503_10_gram381_run0_eq : (box17503_10_gram377_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_10_gram381_run0 := by decide +kernel

private theorem box17503_10_gram381_run : box17503_10_gram377_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_10_gram381_run0 :=
  box17503_10_gram381_run0_eq

private def box17503_10_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram381_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram381_left : Option (Grid 11) := box17503_10_gram381_leftRows.map Grid.ofRows
private theorem box17503_10_gram381_left_eq : splitChild? row17503Orientation.signs box17503_10_gram381_run0 0 0 1 8 (186794272551659) false = box17503_10_gram381_left := by decide +kernel

private def box17503_10_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram381_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram381_right : Option (Grid 11) := box17503_10_gram381_rightRows.map Grid.ofRows
private theorem box17503_10_gram381_right_eq : splitChild? row17503Orientation.signs box17503_10_gram381_run0 0 0 1 8 (186794272551659) true = box17503_10_gram381_right := by decide +kernel

private def box17503_10_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram381_left.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a85198954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram382_run0 : Option (Grid 11) := box17503_10_gram382_run0Rows.map Grid.ofRows
private theorem box17503_10_gram382_run0_eq : (box17503_10_gram381_left.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a85198954384a1a38193814381a0818031)) = box17503_10_gram382_run0 := by decide +kernel

private def box17503_10_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a8))).map Grid.toRows)
private def box17503_10_gram382_run8 : Option (Grid 11) := box17503_10_gram382_run8Rows.map Grid.ofRows
private theorem box17503_10_gram382_run8_eq : (box17503_10_gram382_run0.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a8)) = box17503_10_gram382_run8 := by decide +kernel

private def box17503_10_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a8))).map Grid.toRows)
private def box17503_10_gram382_run16 : Option (Grid 11) := box17503_10_gram382_run16Rows.map Grid.ofRows
private theorem box17503_10_gram382_run16_eq : (box17503_10_gram382_run8.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a8)) = box17503_10_gram382_run16 := by decide +kernel

private def box17503_10_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run16.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198))).map Grid.toRows)
private def box17503_10_gram382_run24 : Option (Grid 11) := box17503_10_gram382_run24Rows.map Grid.ofRows
private theorem box17503_10_gram382_run24_eq : (box17503_10_gram382_run16.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198)) = box17503_10_gram382_run24 := by decide +kernel

private def box17503_10_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run24.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285))).map Grid.toRows)
private def box17503_10_gram382_run32 : Option (Grid 11) := box17503_10_gram382_run32Rows.map Grid.ofRows
private theorem box17503_10_gram382_run32_eq : (box17503_10_gram382_run24.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285)) = box17503_10_gram382_run32 := by decide +kernel

private def box17503_10_gram382_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run32.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285))).map Grid.toRows)
private def box17503_10_gram382_run40 : Option (Grid 11) := box17503_10_gram382_run40Rows.map Grid.ofRows
private theorem box17503_10_gram382_run40_eq : (box17503_10_gram382_run32.bind (run row17503Orientation.signs 8 0xa2858231321021a0a285823121a03210a285)) = box17503_10_gram382_run40 := by decide +kernel

private def box17503_10_gram382_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_run40.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram382_run48 : Option (Grid 11) := box17503_10_gram382_run48Rows.map Grid.ofRows
private theorem box17503_10_gram382_run48_eq : (box17503_10_gram382_run40.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram382_run48 := by decide +kernel

private theorem box17503_10_gram382_run : box17503_10_gram381_left.bind (run row17503Orientation.signs 49 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a85198954384a1a38193814381a0818031) = box17503_10_gram382_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a85198954384a1a38193814381a0818031 box17503_10_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a8 box17503_10_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a8 box17503_10_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198 box17503_10_gram382_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285 box17503_10_gram382_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa2858231321021a0a285823121a03210a285 box17503_10_gram382_run40_eq (box17503_10_gram382_run48_eq))))))

private def box17503_10_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram382_run48 0 0 1 10 (92480997350718) false).map Grid.toRows)
private def box17503_10_gram382_left : Option (Grid 11) := box17503_10_gram382_leftRows.map Grid.ofRows
private theorem box17503_10_gram382_left_eq : splitChild? row17503Orientation.signs box17503_10_gram382_run48 0 0 1 10 (92480997350718) false = box17503_10_gram382_left := by decide +kernel

private def box17503_10_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram382_run48 0 0 1 10 (92480997350718) true).map Grid.toRows)
private def box17503_10_gram382_right : Option (Grid 11) := box17503_10_gram382_rightRows.map Grid.ofRows
private theorem box17503_10_gram382_right_eq : splitChild? row17503Orientation.signs box17503_10_gram382_run48 0 0 1 10 (92480997350718) true = box17503_10_gram382_right := by decide +kernel

private def box17503_10_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a951a89276a2858243504397a184a154a172a142a140a1a381a941a04121a0))).map Grid.toRows)
private def box17503_10_gram383_run0 : Option (Grid 11) := box17503_10_gram383_run0Rows.map Grid.ofRows
private theorem box17503_10_gram383_run0_eq : (box17503_10_gram382_left.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a951a89276a2858243504397a184a154a172a142a140a1a381a941a04121a0)) = box17503_10_gram383_run0 := by decide +kernel

private def box17503_10_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram383_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a951a89276a2858243504397a184a1))).map Grid.toRows)
private def box17503_10_gram383_run8 : Option (Grid 11) := box17503_10_gram383_run8Rows.map Grid.ofRows
private theorem box17503_10_gram383_run8_eq : (box17503_10_gram383_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321032a921a951a89276a2858243504397a184a1)) = box17503_10_gram383_run8 := by decide +kernel

private def box17503_10_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram383_run8.bind (run row17503Orientation.signs 6 0xa52121305120a210321032a9))).map Grid.toRows)
private def box17503_10_gram383_run16 : Option (Grid 11) := box17503_10_gram383_run16Rows.map Grid.ofRows
private theorem box17503_10_gram383_run16_eq : (box17503_10_gram383_run8.bind (run row17503Orientation.signs 6 0xa52121305120a210321032a9)) = box17503_10_gram383_run16 := by decide +kernel

private theorem box17503_10_gram383_run : box17503_10_gram382_left.bind (run row17503Orientation.signs 22 0xa52121305120a210321032a921a951a89276a2858243504397a184a154a172a142a140a1a381a941a04121a0) = box17503_10_gram383_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa52121305120a210321032a921a951a89276a2858243504397a184a154a172a142a140a1a381a941a04121a0 box17503_10_gram383_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa52121305120a210321032a921a951a89276a2858243504397a184a1 box17503_10_gram383_run8_eq (box17503_10_gram383_run16_eq))

def box17503_10_gram383 : Tree 11 := .close 22 0xa52121305120a210321032a921a951a89276a2858243504397a184a154a172a142a140a1a381a941a04121a0
private theorem box17503_10_gram383_checked : box17503_10_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram382_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram383_run (by decide +kernel)

private def box17503_10_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram382_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a28591a4718387a184a140a1a081823121a0))).map Grid.toRows)
private def box17503_10_gram384_run0 : Option (Grid 11) := box17503_10_gram384_run0Rows.map Grid.ofRows
private theorem box17503_10_gram384_run0_eq : (box17503_10_gram382_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a28591a4718387a184a140a1a081823121a0)) = box17503_10_gram384_run0 := by decide +kernel

private def box17503_10_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram384_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a285))).map Grid.toRows)
private def box17503_10_gram384_run8 : Option (Grid 11) := box17503_10_gram384_run8Rows.map Grid.ofRows
private theorem box17503_10_gram384_run8_eq : (box17503_10_gram384_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a285)) = box17503_10_gram384_run8 := by decide +kernel

private def box17503_10_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram384_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a1))).map Grid.toRows)
private def box17503_10_gram384_run16 : Option (Grid 11) := box17503_10_gram384_run16Rows.map Grid.ofRows
private theorem box17503_10_gram384_run16_eq : (box17503_10_gram384_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824397a192a172a1)) = box17503_10_gram384_run16 := by decide +kernel

private def box17503_10_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram384_run16.bind (run row17503Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box17503_10_gram384_run24 : Option (Grid 11) := box17503_10_gram384_run24Rows.map Grid.ofRows
private theorem box17503_10_gram384_run24_eq : (box17503_10_gram384_run16.bind (run row17503Orientation.signs 1 0x21a9)) = box17503_10_gram384_run24 := by decide +kernel

private theorem box17503_10_gram384_run : box17503_10_gram382_right.bind (run row17503Orientation.signs 25 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a28591a4718387a184a140a1a081823121a0) = box17503_10_gram384_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a28591a4718387a184a140a1a081823121a0 box17503_10_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a285 box17503_10_gram384_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a921a772969276a285824397a192a172a1 box17503_10_gram384_run16_eq (box17503_10_gram384_run24_eq)))

def box17503_10_gram384 : Tree 11 := .close 25 0x21a921a772969276a285824397a192a172a142a14381a94121a04210321091a8a28591a4718387a184a140a1a081823121a0
private theorem box17503_10_gram384_checked : box17503_10_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram382_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram384_run (by decide +kernel)

def box17503_10_gram382 : Tree 11 := .split 49 0xa2858231321021a0a285823121a03210a285823121a03210a285823121a03210a285823121a03210a251425121a053a85198954354a1a251a341a041403121a053a85198954354a14381a341a041403151a85198954384a1a38193814381a0818031 1 10 (92480997350718) box17503_10_gram383 box17503_10_gram384
private theorem box17503_10_gram382_checked : box17503_10_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram381_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram382_run box17503_10_gram382_left_eq box17503_10_gram382_right_eq box17503_10_gram383_checked box17503_10_gram384_checked

private def box17503_10_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram381_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384823121a0a210a3814381a0818431))).map Grid.toRows)
private def box17503_10_gram385_run0 : Option (Grid 11) := box17503_10_gram385_run0Rows.map Grid.ofRows
private theorem box17503_10_gram385_run0_eq : (box17503_10_gram381_right.bind (run row17503Orientation.signs 8 0x312032a882a5a285a384823121a0a210a3814381a0818431)) = box17503_10_gram385_run0 := by decide +kernel

private def box17503_10_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram385_run0.bind (run row17503Orientation.signs 4 0x312032a882a5a285))).map Grid.toRows)
private def box17503_10_gram385_run8 : Option (Grid 11) := box17503_10_gram385_run8Rows.map Grid.ofRows
private theorem box17503_10_gram385_run8_eq : (box17503_10_gram385_run0.bind (run row17503Orientation.signs 4 0x312032a882a5a285)) = box17503_10_gram385_run8 := by decide +kernel

private theorem box17503_10_gram385_run : box17503_10_gram381_right.bind (run row17503Orientation.signs 12 0x312032a882a5a285a384823121a0a210a3814381a0818431) = box17503_10_gram385_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x312032a882a5a285a384823121a0a210a3814381a0818431 box17503_10_gram385_run0_eq (box17503_10_gram385_run8_eq)

def box17503_10_gram385 : Tree 11 := .close 12 0x312032a882a5a285a384823121a0a210a3814381a0818431
private theorem box17503_10_gram385_checked : box17503_10_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram381_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram385_run (by decide +kernel)

def box17503_10_gram381 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (186794272551659) box17503_10_gram382 box17503_10_gram385
private theorem box17503_10_gram381_checked : box17503_10_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram377_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram381_run box17503_10_gram381_left_eq box17503_10_gram381_right_eq box17503_10_gram382_checked box17503_10_gram385_checked

def box17503_10_gram377 : Tree 11 := .split 10 0x321021a0a310a0414031438191a451a484a1a081 8 10 (-136319630653018) box17503_10_gram378 box17503_10_gram381
private theorem box17503_10_gram377_checked : box17503_10_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram369_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram377_run box17503_10_gram377_left_eq box17503_10_gram377_right_eq box17503_10_gram378_checked box17503_10_gram381_checked

def box17503_10_gram369 : Tree 11 := .split 1 0x8431 1 10 (86218335450390) box17503_10_gram370 box17503_10_gram377
private theorem box17503_10_gram369_checked : box17503_10_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram353_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram369_run box17503_10_gram369_left_eq box17503_10_gram369_right_eq box17503_10_gram370_checked box17503_10_gram377_checked

def box17503_10_gram353 : Tree 11 := .split 1 0xa285 1 8 (174642295447019) box17503_10_gram354 box17503_10_gram369
theorem box17503_10_gram353_checked : box17503_10_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram352_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram353_run box17503_10_gram353_left_eq box17503_10_gram353_right_eq box17503_10_gram354_checked box17503_10_gram369_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
