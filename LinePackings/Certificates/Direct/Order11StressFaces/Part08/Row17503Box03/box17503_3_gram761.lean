module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram761_run : box17503_3_gram760_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram760_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram760_left

private def box17503_3_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram761_left : Option (Grid 11) := box17503_3_gram761_leftRows.map Grid.ofRows
private theorem box17503_3_gram761_left_eq : splitChild? row17503Orientation.signs box17503_3_gram760_left 0 0 1 8 (171043600849265) false = box17503_3_gram761_left := by decide +kernel

private def box17503_3_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram761_right : Option (Grid 11) := box17503_3_gram761_rightRows.map Grid.ofRows
private theorem box17503_3_gram761_right_eq : splitChild? row17503Orientation.signs box17503_3_gram760_left 0 0 1 8 (171043600849265) true = box17503_3_gram761_right := by decide +kernel

private def box17503_3_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram761_left.bind (run row17503Orientation.signs 4 0x9031918393818031))).map Grid.toRows)
private def box17503_3_gram762_run0 : Option (Grid 11) := box17503_3_gram762_run0Rows.map Grid.ofRows
private theorem box17503_3_gram762_run0_eq : (box17503_3_gram761_left.bind (run row17503Orientation.signs 4 0x9031918393818031)) = box17503_3_gram762_run0 := by decide +kernel

private theorem box17503_3_gram762_run : box17503_3_gram761_left.bind (run row17503Orientation.signs 4 0x9031918393818031) = box17503_3_gram762_run0 :=
  box17503_3_gram762_run0_eq

private def box17503_3_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram762_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram762_left : Option (Grid 11) := box17503_3_gram762_leftRows.map Grid.ofRows
private theorem box17503_3_gram762_left_eq : splitChild? row17503Orientation.signs box17503_3_gram762_run0 0 0 1 10 (131618257127873) false = box17503_3_gram762_left := by decide +kernel

private def box17503_3_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram762_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram762_right : Option (Grid 11) := box17503_3_gram762_rightRows.map Grid.ofRows
private theorem box17503_3_gram762_right_eq : splitChild? row17503Orientation.signs box17503_3_gram762_run0 0 0 1 10 (131618257127873) true = box17503_3_gram762_right := by decide +kernel

private theorem box17503_3_gram763_run : box17503_3_gram762_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram762_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram762_left

private def box17503_3_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram762_left 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram763_left : Option (Grid 11) := box17503_3_gram763_leftRows.map Grid.ofRows
private theorem box17503_3_gram763_left_eq : splitChild? row17503Orientation.signs box17503_3_gram762_left 0 0 8 10 (-80163107474708) false = box17503_3_gram763_left := by decide +kernel

private def box17503_3_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram762_left 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram763_right : Option (Grid 11) := box17503_3_gram763_rightRows.map Grid.ofRows
private theorem box17503_3_gram763_right_eq : splitChild? row17503Orientation.signs box17503_3_gram762_left 0 0 8 10 (-80163107474708) true = box17503_3_gram763_right := by decide +kernel

private def box17503_3_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram763_left.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_3_gram764_run0 : Option (Grid 11) := box17503_3_gram764_run0Rows.map Grid.ofRows
private theorem box17503_3_gram764_run0_eq : (box17503_3_gram763_left.bind (run row17503Orientation.signs 8 0x74a1745175a154a1a25175a853a891a851a884a1a381)) = box17503_3_gram764_run0 := by decide +kernel

private def box17503_3_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram764_run0.bind (run row17503Orientation.signs 3 0x74a1745175a1))).map Grid.toRows)
private def box17503_3_gram764_run8 : Option (Grid 11) := box17503_3_gram764_run8Rows.map Grid.ofRows
private theorem box17503_3_gram764_run8_eq : (box17503_3_gram764_run0.bind (run row17503Orientation.signs 3 0x74a1745175a1)) = box17503_3_gram764_run8 := by decide +kernel

private theorem box17503_3_gram764_run : box17503_3_gram763_left.bind (run row17503Orientation.signs 11 0x74a1745175a154a1a25175a853a891a851a884a1a381) = box17503_3_gram764_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x74a1745175a154a1a25175a853a891a851a884a1a381 box17503_3_gram764_run0_eq (box17503_3_gram764_run8_eq)

private def box17503_3_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram764_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram764_left : Option (Grid 11) := box17503_3_gram764_leftRows.map Grid.ofRows
private theorem box17503_3_gram764_left_eq : splitChild? row17503Orientation.signs box17503_3_gram764_run8 0 0 1 8 (158596804176731) false = box17503_3_gram764_left := by decide +kernel

private def box17503_3_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram764_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram764_right : Option (Grid 11) := box17503_3_gram764_rightRows.map Grid.ofRows
private theorem box17503_3_gram764_right_eq : splitChild? row17503Orientation.signs box17503_3_gram764_run8 0 0 1 8 (158596804176731) true = box17503_3_gram764_right := by decide +kernel

private def box17503_3_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram764_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram765_run0 : Option (Grid 11) := box17503_3_gram765_run0Rows.map Grid.ofRows
private theorem box17503_3_gram765_run0_eq : (box17503_3_gram764_left.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031)) = box17503_3_gram765_run0 := by decide +kernel

private def box17503_3_gram765_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram765_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram765_run8 : Option (Grid 11) := box17503_3_gram765_run8Rows.map Grid.ofRows
private theorem box17503_3_gram765_run8_eq : (box17503_3_gram765_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a985)) = box17503_3_gram765_run8 := by decide +kernel

private def box17503_3_gram765_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram765_run8.bind (run row17503Orientation.signs 7 0x9276928597a4954354a193814381))).map Grid.toRows)
private def box17503_3_gram765_run16 : Option (Grid 11) := box17503_3_gram765_run16Rows.map Grid.ofRows
private theorem box17503_3_gram765_run16_eq : (box17503_3_gram765_run8.bind (run row17503Orientation.signs 7 0x9276928597a4954354a193814381)) = box17503_3_gram765_run16 := by decide +kernel

private theorem box17503_3_gram765_run : box17503_3_gram764_left.bind (run row17503Orientation.signs 23 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031) = box17503_3_gram765_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031 box17503_3_gram765_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a985 box17503_3_gram765_run8_eq (box17503_3_gram765_run16_eq))

def box17503_3_gram765 : Tree 11 := .close 23 0x9276928597a4954354a193814381725182a0215053a891a851a850a8a9859184954384a1a38193814381a0818031
private theorem box17503_3_gram765_checked : box17503_3_gram765.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram764_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram765_run (by decide +kernel)

private def box17503_3_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram764_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram766_run0 : Option (Grid 11) := box17503_3_gram766_run0Rows.map Grid.ofRows
private theorem box17503_3_gram766_run0_eq : (box17503_3_gram764_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031)) = box17503_3_gram766_run0 := by decide +kernel

private def box17503_3_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram766_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a8))).map Grid.toRows)
private def box17503_3_gram766_run8 : Option (Grid 11) := box17503_3_gram766_run8Rows.map Grid.ofRows
private theorem box17503_3_gram766_run8_eq : (box17503_3_gram766_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a8)) = box17503_3_gram766_run8 := by decide +kernel

private def box17503_3_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram766_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543))).map Grid.toRows)
private def box17503_3_gram766_run16 : Option (Grid 11) := box17503_3_gram766_run16Rows.map Grid.ofRows
private theorem box17503_3_gram766_run16_eq : (box17503_3_gram766_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543)) = box17503_3_gram766_run16 := by decide +kernel

private def box17503_3_gram766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram766_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram766_run24 : Option (Grid 11) := box17503_3_gram766_run24Rows.map Grid.ofRows
private theorem box17503_3_gram766_run24_eq : (box17503_3_gram766_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram766_run24 := by decide +kernel

private theorem box17503_3_gram766_run : box17503_3_gram764_right.bind (run row17503Orientation.signs 25 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031) = box17503_3_gram766_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031 box17503_3_gram766_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a8 box17503_3_gram766_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285928597a491a49543 box17503_3_gram766_run16_eq (box17503_3_gram766_run24_eq)))

def box17503_3_gram766 : Tree 11 := .close 25 0x21a7219772969276a285928597a491a4954354a19381725182a0215053a891a851a850a8a9859543a38193814381a0818031
private theorem box17503_3_gram766_checked : box17503_3_gram766.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram764_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram766_run (by decide +kernel)

def box17503_3_gram764 : Tree 11 := .split 11 0x74a1745175a154a1a25175a853a891a851a884a1a381 1 8 (158596804176731) box17503_3_gram765 box17503_3_gram766
private theorem box17503_3_gram764_checked : box17503_3_gram764.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram763_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram764_run box17503_3_gram764_left_eq box17503_3_gram764_right_eq box17503_3_gram765_checked box17503_3_gram766_checked

private def box17503_3_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram763_right.bind (run row17503Orientation.signs 8 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a154a1a081a25175a851a8a08384a1a381))).map Grid.toRows)
private def box17503_3_gram767_run0 : Option (Grid 11) := box17503_3_gram767_run0Rows.map Grid.ofRows
private theorem box17503_3_gram767_run0_eq : (box17503_3_gram763_right.bind (run row17503Orientation.signs 8 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a154a1a081a25175a851a8a08384a1a381)) = box17503_3_gram767_run0 := by decide +kernel

private def box17503_3_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram767_run0.bind (run row17503Orientation.signs 8 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a1))).map Grid.toRows)
private def box17503_3_gram767_run8 : Option (Grid 11) := box17503_3_gram767_run8Rows.map Grid.ofRows
private theorem box17503_3_gram767_run8_eq : (box17503_3_gram767_run0.bind (run row17503Orientation.signs 8 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a1)) = box17503_3_gram767_run8 := by decide +kernel

private def box17503_3_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram767_run8.bind (run row17503Orientation.signs 4 0xa28582a053a8a285))).map Grid.toRows)
private def box17503_3_gram767_run16 : Option (Grid 11) := box17503_3_gram767_run16Rows.map Grid.ofRows
private theorem box17503_3_gram767_run16_eq : (box17503_3_gram767_run8.bind (run row17503Orientation.signs 4 0xa28582a053a8a285)) = box17503_3_gram767_run16 := by decide +kernel

private theorem box17503_3_gram767_run : box17503_3_gram763_right.bind (run row17503Orientation.signs 20 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a154a1a081a25175a851a8a08384a1a381) = box17503_3_gram767_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a154a1a081a25175a851a8a08384a1a381 box17503_3_gram767_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a1 box17503_3_gram767_run8_eq (box17503_3_gram767_run16_eq))

private def box17503_3_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram767_run16 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram767_left : Option (Grid 11) := box17503_3_gram767_leftRows.map Grid.ofRows
private theorem box17503_3_gram767_left_eq : splitChild? row17503Orientation.signs box17503_3_gram767_run16 0 0 1 8 (158596804176731) false = box17503_3_gram767_left := by decide +kernel

private def box17503_3_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram767_run16 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram767_right : Option (Grid 11) := box17503_3_gram767_rightRows.map Grid.ofRows
private theorem box17503_3_gram767_right_eq : splitChild? row17503Orientation.signs box17503_3_gram767_run16 0 0 1 8 (158596804176731) true = box17503_3_gram767_right := by decide +kernel

private def box17503_3_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram767_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a14381a0818031))).map Grid.toRows)
private def box17503_3_gram768_run0 : Option (Grid 11) := box17503_3_gram768_run0Rows.map Grid.ofRows
private theorem box17503_3_gram768_run0_eq : (box17503_3_gram767_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a14381a0818031)) = box17503_3_gram768_run0 := by decide +kernel

private def box17503_3_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram768_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081))).map Grid.toRows)
private def box17503_3_gram768_run8 : Option (Grid 11) := box17503_3_gram768_run8Rows.map Grid.ofRows
private theorem box17503_3_gram768_run8_eq : (box17503_3_gram768_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a9814081)) = box17503_3_gram768_run8 := by decide +kernel

private theorem box17503_3_gram768_run : box17503_3_gram767_left.bind (run row17503Orientation.signs 13 0x8094905292a1a981408121a050a89184954384a14381a0818031) = box17503_3_gram768_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a981408121a050a89184954384a14381a0818031 box17503_3_gram768_run0_eq (box17503_3_gram768_run8_eq)

def box17503_3_gram768 : Tree 11 := .close 13 0x8094905292a1a981408121a050a89184954384a14381a0818031
private theorem box17503_3_gram768_checked : box17503_3_gram768.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram767_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram768_run (by decide +kernel)

private def box17503_3_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram767_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a021a053a851a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram769_run0 : Option (Grid 11) := box17503_3_gram769_run0Rows.map Grid.ofRows
private theorem box17503_3_gram769_run0_eq : (box17503_3_gram767_right.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a021a053a851a8a985954384a1a38193814381a0818031)) = box17503_3_gram769_run0 := by decide +kernel

private def box17503_3_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram769_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a021a053a851a8))).map Grid.toRows)
private def box17503_3_gram769_run8 : Option (Grid 11) := box17503_3_gram769_run8Rows.map Grid.ofRows
private theorem box17503_3_gram769_run8_eq : (box17503_3_gram769_run0.bind (run row17503Orientation.signs 8 0x9276928597a4954354a14381725182a021a053a851a8)) = box17503_3_gram769_run8 := by decide +kernel

private def box17503_3_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram769_run8.bind (run row17503Orientation.signs 3 0x9276928597a4))).map Grid.toRows)
private def box17503_3_gram769_run16 : Option (Grid 11) := box17503_3_gram769_run16Rows.map Grid.ofRows
private theorem box17503_3_gram769_run16_eq : (box17503_3_gram769_run8.bind (run row17503Orientation.signs 3 0x9276928597a4)) = box17503_3_gram769_run16 := by decide +kernel

private theorem box17503_3_gram769_run : box17503_3_gram767_right.bind (run row17503Orientation.signs 19 0x9276928597a4954354a14381725182a021a053a851a8a985954384a1a38193814381a0818031) = box17503_3_gram769_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276928597a4954354a14381725182a021a053a851a8a985954384a1a38193814381a0818031 box17503_3_gram769_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276928597a4954354a14381725182a021a053a851a8 box17503_3_gram769_run8_eq (box17503_3_gram769_run16_eq))

def box17503_3_gram769 : Tree 11 := .close 19 0x9276928597a4954354a14381725182a021a053a851a8a985954384a1a38193814381a0818031
private theorem box17503_3_gram769_checked : box17503_3_gram769.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram767_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram769_run (by decide +kernel)

def box17503_3_gram767 : Tree 11 := .split 20 0xa28582a053a8a28574a1a37182a0a28571a4745182a075a154a1a081a25175a851a8a08384a1a381 1 8 (158596804176731) box17503_3_gram768 box17503_3_gram769
private theorem box17503_3_gram767_checked : box17503_3_gram767.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram763_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram767_run box17503_3_gram767_left_eq box17503_3_gram767_right_eq box17503_3_gram768_checked box17503_3_gram769_checked

def box17503_3_gram763 : Tree 11 := .split 0 0x0 8 10 (-80163107474708) box17503_3_gram764 box17503_3_gram767
private theorem box17503_3_gram763_checked : box17503_3_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram763_run box17503_3_gram763_left_eq box17503_3_gram763_right_eq box17503_3_gram764_checked box17503_3_gram767_checked

private def box17503_3_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_3_gram770_run0 : Option (Grid 11) := box17503_3_gram770_run0Rows.map Grid.ofRows
private theorem box17503_3_gram770_run0_eq : (box17503_3_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_3_gram770_run0 := by decide +kernel

private theorem box17503_3_gram770_run : box17503_3_gram762_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_3_gram770_run0 :=
  box17503_3_gram770_run0_eq

private def box17503_3_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram770_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram770_left : Option (Grid 11) := box17503_3_gram770_leftRows.map Grid.ofRows
private theorem box17503_3_gram770_left_eq : splitChild? row17503Orientation.signs box17503_3_gram770_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram770_left := by decide +kernel

private def box17503_3_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram770_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram770_right : Option (Grid 11) := box17503_3_gram770_rightRows.map Grid.ofRows
private theorem box17503_3_gram770_right_eq : splitChild? row17503Orientation.signs box17503_3_gram770_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram770_right := by decide +kernel

private def box17503_3_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram770_left.bind (run row17503Orientation.signs 7 0x54a1a251503153a891a851a884a1))).map Grid.toRows)
private def box17503_3_gram771_run0 : Option (Grid 11) := box17503_3_gram771_run0Rows.map Grid.ofRows
private theorem box17503_3_gram771_run0_eq : (box17503_3_gram770_left.bind (run row17503Orientation.signs 7 0x54a1a251503153a891a851a884a1)) = box17503_3_gram771_run0 := by decide +kernel

private theorem box17503_3_gram771_run : box17503_3_gram770_left.bind (run row17503Orientation.signs 7 0x54a1a251503153a891a851a884a1) = box17503_3_gram771_run0 :=
  box17503_3_gram771_run0_eq

private def box17503_3_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram771_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram771_left : Option (Grid 11) := box17503_3_gram771_leftRows.map Grid.ofRows
private theorem box17503_3_gram771_left_eq : splitChild? row17503Orientation.signs box17503_3_gram771_run0 0 0 1 8 (158596804176731) false = box17503_3_gram771_left := by decide +kernel

private def box17503_3_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram771_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram771_right : Option (Grid 11) := box17503_3_gram771_rightRows.map Grid.ofRows
private theorem box17503_3_gram771_right_eq : splitChild? row17503Orientation.signs box17503_3_gram771_run0 0 0 1 8 (158596804176731) true = box17503_3_gram771_right := by decide +kernel

private def box17503_3_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram771_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram772_run0 : Option (Grid 11) := box17503_3_gram772_run0Rows.map Grid.ofRows
private theorem box17503_3_gram772_run0_eq : (box17503_3_gram771_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3954387a184a1a38193814381a0818031)) = box17503_3_gram772_run0 := by decide +kernel

private def box17503_3_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram772_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3))).map Grid.toRows)
private def box17503_3_gram772_run8 : Option (Grid 11) := box17503_3_gram772_run8Rows.map Grid.ofRows
private theorem box17503_3_gram772_run8_eq : (box17503_3_gram772_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3)) = box17503_3_gram772_run8 := by decide +kernel

private def box17503_3_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram772_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a19381438174517251))).map Grid.toRows)
private def box17503_3_gram772_run16 : Option (Grid 11) := box17503_3_gram772_run16Rows.map Grid.ofRows
private theorem box17503_3_gram772_run16_eq : (box17503_3_gram772_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a491a4a94374a19381438174517251)) = box17503_3_gram772_run16 := by decide +kernel

private def box17503_3_gram772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram772_run16.bind (run row17503Orientation.signs 6 0x321032a921a993a89276a285))).map Grid.toRows)
private def box17503_3_gram772_run24 : Option (Grid 11) := box17503_3_gram772_run24Rows.map Grid.ofRows
private theorem box17503_3_gram772_run24_eq : (box17503_3_gram772_run16.bind (run row17503Orientation.signs 6 0x321032a921a993a89276a285)) = box17503_3_gram772_run24 := by decide +kernel

private theorem box17503_3_gram772_run : box17503_3_gram771_left.bind (run row17503Orientation.signs 30 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3954387a184a1a38193814381a0818031) = box17503_3_gram772_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3954387a184a1a38193814381a0818031 box17503_3_gram772_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3 box17503_3_gram772_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a993a89276a28597a491a4a94374a19381438174517251 box17503_3_gram772_run16_eq (box17503_3_gram772_run24_eq)))

def box17503_3_gram772 : Tree 11 := .close 30 0x321032a921a993a89276a28597a491a4a94374a1938143817451725182a0215075a891a851a850a8a98587a3954387a184a1a38193814381a0818031
private theorem box17503_3_gram772_checked : box17503_3_gram772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram771_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram772_run (by decide +kernel)

private def box17503_3_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram771_right.bind (run row17503Orientation.signs 8 0x1093905292a19381a94195a891a4a251a941215091a851a850a8a985954393814381a08184318031))).map Grid.toRows)
private def box17503_3_gram773_run0 : Option (Grid 11) := box17503_3_gram773_run0Rows.map Grid.ofRows
private theorem box17503_3_gram773_run0_eq : (box17503_3_gram771_right.bind (run row17503Orientation.signs 8 0x1093905292a19381a94195a891a4a251a941215091a851a850a8a985954393814381a08184318031)) = box17503_3_gram773_run0 := by decide +kernel

private def box17503_3_gram773_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram773_run0.bind (run row17503Orientation.signs 8 0x1093905292a19381a94195a891a4a251a941215091a851a8))).map Grid.toRows)
private def box17503_3_gram773_run8 : Option (Grid 11) := box17503_3_gram773_run8Rows.map Grid.ofRows
private theorem box17503_3_gram773_run8_eq : (box17503_3_gram773_run0.bind (run row17503Orientation.signs 8 0x1093905292a19381a94195a891a4a251a941215091a851a8)) = box17503_3_gram773_run8 := by decide +kernel

private def box17503_3_gram773_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram773_run8.bind (run row17503Orientation.signs 4 0x1093905292a19381))).map Grid.toRows)
private def box17503_3_gram773_run16 : Option (Grid 11) := box17503_3_gram773_run16Rows.map Grid.ofRows
private theorem box17503_3_gram773_run16_eq : (box17503_3_gram773_run8.bind (run row17503Orientation.signs 4 0x1093905292a19381)) = box17503_3_gram773_run16 := by decide +kernel

private theorem box17503_3_gram773_run : box17503_3_gram771_right.bind (run row17503Orientation.signs 20 0x1093905292a19381a94195a891a4a251a941215091a851a850a8a985954393814381a08184318031) = box17503_3_gram773_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x1093905292a19381a94195a891a4a251a941215091a851a850a8a985954393814381a08184318031 box17503_3_gram773_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x1093905292a19381a94195a891a4a251a941215091a851a8 box17503_3_gram773_run8_eq (box17503_3_gram773_run16_eq))

def box17503_3_gram773 : Tree 11 := .close 20 0x1093905292a19381a94195a891a4a251a941215091a851a850a8a985954393814381a08184318031
private theorem box17503_3_gram773_checked : box17503_3_gram773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram771_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram773_run (by decide +kernel)

def box17503_3_gram771 : Tree 11 := .split 7 0x54a1a251503153a891a851a884a1 1 8 (158596804176731) box17503_3_gram772 box17503_3_gram773
private theorem box17503_3_gram771_checked : box17503_3_gram771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram770_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram771_run box17503_3_gram771_left_eq box17503_3_gram771_right_eq box17503_3_gram772_checked box17503_3_gram773_checked

private def box17503_3_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram770_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1))).map Grid.toRows)
private def box17503_3_gram774_run0 : Option (Grid 11) := box17503_3_gram774_run0Rows.map Grid.ofRows
private theorem box17503_3_gram774_run0_eq : (box17503_3_gram770_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1)) = box17503_3_gram774_run0 := by decide +kernel

private theorem box17503_3_gram774_run : box17503_3_gram770_right.bind (run row17503Orientation.signs 6 0x54a1a25153a891a851a884a1) = box17503_3_gram774_run0 :=
  box17503_3_gram774_run0_eq

private def box17503_3_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram774_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram774_left : Option (Grid 11) := box17503_3_gram774_leftRows.map Grid.ofRows
private theorem box17503_3_gram774_left_eq : splitChild? row17503Orientation.signs box17503_3_gram774_run0 0 0 1 8 (158596804176731) false = box17503_3_gram774_left := by decide +kernel

private def box17503_3_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram774_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram774_right : Option (Grid 11) := box17503_3_gram774_rightRows.map Grid.ofRows
private theorem box17503_3_gram774_right_eq : splitChild? row17503Orientation.signs box17503_3_gram774_run0 0 0 1 8 (158596804176731) true = box17503_3_gram774_right := by decide +kernel

private def box17503_3_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram774_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a98587a3954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram775_run0 : Option (Grid 11) := box17503_3_gram775_run0Rows.map Grid.ofRows
private theorem box17503_3_gram775_run0_eq : (box17503_3_gram774_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a98587a3954384a1a38193814381a0818031)) = box17503_3_gram775_run0 := by decide +kernel

private def box17503_3_gram775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram775_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram775_run8 : Option (Grid 11) := box17503_3_gram775_run8Rows.map Grid.ofRows
private theorem box17503_3_gram775_run8_eq : (box17503_3_gram775_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a985)) = box17503_3_gram775_run8 := by decide +kernel

private def box17503_3_gram775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram775_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251))).map Grid.toRows)
private def box17503_3_gram775_run16 : Option (Grid 11) := box17503_3_gram775_run16Rows.map Grid.ofRows
private theorem box17503_3_gram775_run16_eq : (box17503_3_gram775_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a285928597a4954374a154a1438174517251)) = box17503_3_gram775_run16 := by decide +kernel

private def box17503_3_gram775_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram775_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285))).map Grid.toRows)
private def box17503_3_gram775_run24 : Option (Grid 11) := box17503_3_gram775_run24Rows.map Grid.ofRows
private theorem box17503_3_gram775_run24_eq : (box17503_3_gram775_run16.bind (run row17503Orientation.signs 6 0x429882a742a772969276a285)) = box17503_3_gram775_run24 := by decide +kernel

private theorem box17503_3_gram775_run : box17503_3_gram774_left.bind (run row17503Orientation.signs 30 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a98587a3954384a1a38193814381a0818031) = box17503_3_gram775_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a98587a3954384a1a38193814381a0818031 box17503_3_gram775_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a985 box17503_3_gram775_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429882a742a772969276a285928597a4954374a154a1438174517251 box17503_3_gram775_run16_eq (box17503_3_gram775_run24_eq)))

def box17503_3_gram775 : Tree 11 := .close 30 0x429882a742a772969276a285928597a4954374a154a1438174517251425182a0215075a853a851a850a8a98587a3954384a1a38193814381a0818031
private theorem box17503_3_gram775_checked : box17503_3_gram775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram774_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram775_run (by decide +kernel)

private def box17503_3_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram774_right.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram776_run0 : Option (Grid 11) := box17503_3_gram776_run0Rows.map Grid.ofRows
private theorem box17503_3_gram776_run0_eq : (box17503_3_gram774_right.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a981a38193814381a0818031)) = box17503_3_gram776_run0 := by decide +kernel

private def box17503_3_gram776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram776_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943))).map Grid.toRows)
private def box17503_3_gram776_run8 : Option (Grid 11) := box17503_3_gram776_run8Rows.map Grid.ofRows
private theorem box17503_3_gram776_run8_eq : (box17503_3_gram776_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943)) = box17503_3_gram776_run8 := by decide +kernel

private def box17503_3_gram776_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram776_run8.bind (run row17503Orientation.signs 6 0x93212130321032a921a993a8))).map Grid.toRows)
private def box17503_3_gram776_run16 : Option (Grid 11) := box17503_3_gram776_run16Rows.map Grid.ofRows
private theorem box17503_3_gram776_run16_eq : (box17503_3_gram776_run8.bind (run row17503Orientation.signs 6 0x93212130321032a921a993a8)) = box17503_3_gram776_run16 := by decide +kernel

private theorem box17503_3_gram776_run : box17503_3_gram774_right.bind (run row17503Orientation.signs 22 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a981a38193814381a0818031) = box17503_3_gram776_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a981a38193814381a0818031 box17503_3_gram776_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943 box17503_3_gram776_run8_eq (box17503_3_gram776_run16_eq))

def box17503_3_gram776 : Tree 11 := .close 22 0x93212130321032a921a993a8a28591a4a943438182a093a8a985a943954384a1a981a38193814381a0818031
private theorem box17503_3_gram776_checked : box17503_3_gram776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram774_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram776_run (by decide +kernel)

def box17503_3_gram774 : Tree 11 := .split 6 0x54a1a25153a891a851a884a1 1 8 (158596804176731) box17503_3_gram775 box17503_3_gram776
private theorem box17503_3_gram774_checked : box17503_3_gram774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram770_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram774_run box17503_3_gram774_left_eq box17503_3_gram774_right_eq box17503_3_gram775_checked box17503_3_gram776_checked

def box17503_3_gram770 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-80163107474708) box17503_3_gram771 box17503_3_gram774
private theorem box17503_3_gram770_checked : box17503_3_gram770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram770_run box17503_3_gram770_left_eq box17503_3_gram770_right_eq box17503_3_gram771_checked box17503_3_gram774_checked

def box17503_3_gram762 : Tree 11 := .split 4 0x9031918393818031 1 10 (131618257127873) box17503_3_gram763 box17503_3_gram770
private theorem box17503_3_gram762_checked : box17503_3_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram761_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram762_run box17503_3_gram762_left_eq box17503_3_gram762_right_eq box17503_3_gram763_checked box17503_3_gram770_checked

private def box17503_3_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram761_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_3_gram777_run0 : Option (Grid 11) := box17503_3_gram777_run0Rows.map Grid.ofRows
private theorem box17503_3_gram777_run0_eq : (box17503_3_gram761_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_3_gram777_run0 := by decide +kernel

private theorem box17503_3_gram777_run : box17503_3_gram761_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_3_gram777_run0 :=
  box17503_3_gram777_run0_eq

private def box17503_3_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram777_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram777_left : Option (Grid 11) := box17503_3_gram777_leftRows.map Grid.ofRows
private theorem box17503_3_gram777_left_eq : splitChild? row17503Orientation.signs box17503_3_gram777_run0 0 0 1 10 (131618257127873) false = box17503_3_gram777_left := by decide +kernel

private def box17503_3_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram777_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram777_right : Option (Grid 11) := box17503_3_gram777_rightRows.map Grid.ofRows
private theorem box17503_3_gram777_right_eq : splitChild? row17503Orientation.signs box17503_3_gram777_run0 0 0 1 10 (131618257127873) true = box17503_3_gram777_right := by decide +kernel

private def box17503_3_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram777_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_3_gram778_run0 : Option (Grid 11) := box17503_3_gram778_run0Rows.map Grid.ofRows
private theorem box17503_3_gram778_run0_eq : (box17503_3_gram777_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_3_gram778_run0 := by decide +kernel

private theorem box17503_3_gram778_run : box17503_3_gram777_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_3_gram778_run0 :=
  box17503_3_gram778_run0_eq

private def box17503_3_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram778_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram778_left : Option (Grid 11) := box17503_3_gram778_leftRows.map Grid.ofRows
private theorem box17503_3_gram778_left_eq : splitChild? row17503Orientation.signs box17503_3_gram778_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram778_left := by decide +kernel

private def box17503_3_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram778_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram778_right : Option (Grid 11) := box17503_3_gram778_rightRows.map Grid.ofRows
private theorem box17503_3_gram778_right_eq : splitChild? row17503Orientation.signs box17503_3_gram778_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram778_right := by decide +kernel

private def box17503_3_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram778_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381a251a941503153a891a851a884a1a081))).map Grid.toRows)
private def box17503_3_gram779_run0 : Option (Grid 11) := box17503_3_gram779_run0Rows.map Grid.ofRows
private theorem box17503_3_gram779_run0_eq : (box17503_3_gram778_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381a251a941503153a891a851a884a1a081)) = box17503_3_gram779_run0 := by decide +kernel

private def box17503_3_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram779_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381))).map Grid.toRows)
private def box17503_3_gram779_run8 : Option (Grid 11) := box17503_3_gram779_run8Rows.map Grid.ofRows
private theorem box17503_3_gram779_run8_eq : (box17503_3_gram779_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381)) = box17503_3_gram779_run8 := by decide +kernel

private def box17503_3_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram779_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a985))).map Grid.toRows)
private def box17503_3_gram779_run16 : Option (Grid 11) := box17503_3_gram779_run16Rows.map Grid.ofRows
private theorem box17503_3_gram779_run16_eq : (box17503_3_gram779_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a893a891a4a94191a8a985)) = box17503_3_gram779_run16 := by decide +kernel

private def box17503_3_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram779_run16.bind (run row17503Orientation.signs 5 0x931093a8905292a1a391))).map Grid.toRows)
private def box17503_3_gram779_run24 : Option (Grid 11) := box17503_3_gram779_run24Rows.map Grid.ofRows
private theorem box17503_3_gram779_run24_eq : (box17503_3_gram779_run16.bind (run row17503Orientation.signs 5 0x931093a8905292a1a391)) = box17503_3_gram779_run24 := by decide +kernel

private theorem box17503_3_gram779_run : box17503_3_gram778_left.bind (run row17503Orientation.signs 29 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381a251a941503153a891a851a884a1a081) = box17503_3_gram779_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381a251a941503153a891a851a884a1a081 box17503_3_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381 box17503_3_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x931093a8905292a1a391a941903195a893a891a4a94191a8a985 box17503_3_gram779_run16_eq (box17503_3_gram779_run24_eq)))

def box17503_3_gram779 : Tree 11 := .close 29 0x931093a8905292a1a391a941903195a893a891a4a94191a8a98591a495a850a8a985954354a193814381a251a941503153a891a851a884a1a081
private theorem box17503_3_gram779_checked : box17503_3_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram778_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram779_run (by decide +kernel)

private def box17503_3_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram778_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a175a891a851a8))).map Grid.toRows)
private def box17503_3_gram780_run0 : Option (Grid 11) := box17503_3_gram780_run0Rows.map Grid.ofRows
private theorem box17503_3_gram780_run0_eq : (box17503_3_gram778_right.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a175a891a851a8)) = box17503_3_gram780_run0 := by decide +kernel

private def box17503_3_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram780_run0.bind (run row17503Orientation.signs 2 0x53a874a1))).map Grid.toRows)
private def box17503_3_gram780_run8 : Option (Grid 11) := box17503_3_gram780_run8Rows.map Grid.ofRows
private theorem box17503_3_gram780_run8_eq : (box17503_3_gram780_run0.bind (run row17503Orientation.signs 2 0x53a874a1)) = box17503_3_gram780_run8 := by decide +kernel

private theorem box17503_3_gram780_run : box17503_3_gram778_right.bind (run row17503Orientation.signs 10 0x53a874a1a37171a4745175a154a175a891a851a8) = box17503_3_gram780_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a874a1a37171a4745175a154a175a891a851a8 box17503_3_gram780_run0_eq (box17503_3_gram780_run8_eq)

private def box17503_3_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram780_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram780_left : Option (Grid 11) := box17503_3_gram780_leftRows.map Grid.ofRows
private theorem box17503_3_gram780_left_eq : splitChild? row17503Orientation.signs box17503_3_gram780_run8 0 0 1 8 (183490397521799) false = box17503_3_gram780_left := by decide +kernel

private def box17503_3_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram780_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram780_right : Option (Grid 11) := box17503_3_gram780_rightRows.map Grid.ofRows
private theorem box17503_3_gram780_right_eq : splitChild? row17503Orientation.signs box17503_3_gram780_run8 0 0 1 8 (183490397521799) true = box17503_3_gram780_right := by decide +kernel

private def box17503_3_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram780_left.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8a98587a39543a38193814381a0818031))).map Grid.toRows)
private def box17503_3_gram781_run0 : Option (Grid 11) := box17503_3_gram781_run0Rows.map Grid.ofRows
private theorem box17503_3_gram781_run0_eq : (box17503_3_gram780_left.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8a98587a39543a38193814381a0818031)) = box17503_3_gram781_run0 := by decide +kernel

private def box17503_3_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram781_run0.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8))).map Grid.toRows)
private def box17503_3_gram781_run8 : Option (Grid 11) := box17503_3_gram781_run8Rows.map Grid.ofRows
private theorem box17503_3_gram781_run8_eq : (box17503_3_gram781_run0.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8)) = box17503_3_gram781_run8 := by decide +kernel

private def box17503_3_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram781_run8.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a1))).map Grid.toRows)
private def box17503_3_gram781_run16 : Option (Grid 11) := box17503_3_gram781_run16Rows.map Grid.ofRows
private theorem box17503_3_gram781_run16_eq : (box17503_3_gram781_run8.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a1)) = box17503_3_gram781_run16 := by decide +kernel

private def box17503_3_gram781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram781_run16.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a985))).map Grid.toRows)
private def box17503_3_gram781_run24 : Option (Grid 11) := box17503_3_gram781_run24Rows.map Grid.ofRows
private theorem box17503_3_gram781_run24_eq : (box17503_3_gram781_run16.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a985)) = box17503_3_gram781_run24 := by decide +kernel

private def box17503_3_gram781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram781_run24.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081))).map Grid.toRows)
private def box17503_3_gram781_run32 : Option (Grid 11) := box17503_3_gram781_run32Rows.map Grid.ofRows
private theorem box17503_3_gram781_run32_eq : (box17503_3_gram781_run24.bind (run row17503Orientation.signs 8 0x9076709370929762905297a192a190a193819081)) = box17503_3_gram781_run32 := by decide +kernel

private def box17503_3_gram781_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram781_run32.bind (run row17503Orientation.signs 2 0x90767093))).map Grid.toRows)
private def box17503_3_gram781_run40 : Option (Grid 11) := box17503_3_gram781_run40Rows.map Grid.ofRows
private theorem box17503_3_gram781_run40_eq : (box17503_3_gram781_run32.bind (run row17503Orientation.signs 2 0x90767093)) = box17503_3_gram781_run40 := by decide +kernel

private theorem box17503_3_gram781_run : box17503_3_gram780_left.bind (run row17503Orientation.signs 42 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8a98587a39543a38193814381a0818031) = box17503_3_gram781_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8a98587a39543a38193814381a0818031 box17503_3_gram781_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8 box17503_3_gram781_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a1 box17503_3_gram781_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a985 box17503_3_gram781_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9076709370929762905297a192a190a193819081 box17503_3_gram781_run32_eq (box17503_3_gram781_run40_eq)))))

def box17503_3_gram781 : Tree 11 := .close 42 0x9076709370929762905297a192a190a193819081a2517251a94121a091a872969276a98597a491a470839543605287a175a154a192a1a2517251a941215091a851a850a8a98587a39543a38193814381a0818031
private theorem box17503_3_gram781_checked : box17503_3_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram780_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram781_run (by decide +kernel)

private def box17503_3_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram780_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8a9859543504340a193814381a0818431))).map Grid.toRows)
private def box17503_3_gram782_run0 : Option (Grid 11) := box17503_3_gram782_run0Rows.map Grid.ofRows
private theorem box17503_3_gram782_run0_eq : (box17503_3_gram780_right.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8a9859543504340a193814381a0818431)) = box17503_3_gram782_run0 := by decide +kernel

private def box17503_3_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram782_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8))).map Grid.toRows)
private def box17503_3_gram782_run8 : Option (Grid 11) := box17503_3_gram782_run8Rows.map Grid.ofRows
private theorem box17503_3_gram782_run8_eq : (box17503_3_gram782_run0.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8)) = box17503_3_gram782_run8 := by decide +kernel

private def box17503_3_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram782_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a985))).map Grid.toRows)
private def box17503_3_gram782_run16 : Option (Grid 11) := box17503_3_gram782_run16Rows.map Grid.ofRows
private theorem box17503_3_gram782_run16_eq : (box17503_3_gram782_run8.bind (run row17503Orientation.signs 8 0x31909130931093a891a4905292a1a391a941903195a8a985)) = box17503_3_gram782_run16 := by decide +kernel

private def box17503_3_gram782_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram782_run16.bind (run row17503Orientation.signs 4 0x31909130931093a8))).map Grid.toRows)
private def box17503_3_gram782_run24 : Option (Grid 11) := box17503_3_gram782_run24Rows.map Grid.ofRows
private theorem box17503_3_gram782_run24_eq : (box17503_3_gram782_run16.bind (run row17503Orientation.signs 4 0x31909130931093a8)) = box17503_3_gram782_run24 := by decide +kernel

private theorem box17503_3_gram782_run : box17503_3_gram780_right.bind (run row17503Orientation.signs 28 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8a9859543504340a193814381a0818431) = box17503_3_gram782_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8a9859543504340a193814381a0818431 box17503_3_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8 box17503_3_gram782_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x31909130931093a891a4905292a1a391a941903195a8a985 box17503_3_gram782_run16_eq (box17503_3_gram782_run24_eq)))

def box17503_3_gram782 : Tree 11 := .close 28 0x31909130931093a891a4905292a1a391a941903195a8a98591a495439381a251a94191a851a850a8a9859543504340a193814381a0818431
private theorem box17503_3_gram782_checked : box17503_3_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram780_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram782_run (by decide +kernel)

def box17503_3_gram780 : Tree 11 := .split 10 0x53a874a1a37171a4745175a154a175a891a851a8 1 8 (183490397521799) box17503_3_gram781 box17503_3_gram782
private theorem box17503_3_gram780_checked : box17503_3_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram778_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram780_run box17503_3_gram780_left_eq box17503_3_gram780_right_eq box17503_3_gram781_checked box17503_3_gram782_checked

def box17503_3_gram778 : Tree 11 := .split 2 0x84a1a371 8 10 (-80163107474708) box17503_3_gram779 box17503_3_gram780
private theorem box17503_3_gram778_checked : box17503_3_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram777_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram778_run box17503_3_gram778_left_eq box17503_3_gram778_right_eq box17503_3_gram779_checked box17503_3_gram780_checked

private def box17503_3_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram777_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_3_gram783_run0 : Option (Grid 11) := box17503_3_gram783_run0Rows.map Grid.ofRows
private theorem box17503_3_gram783_run0_eq : (box17503_3_gram777_right.bind (run row17503Orientation.signs 8 0x954354a193814381a94153a891a851a891a451a484a1a371)) = box17503_3_gram783_run0 := by decide +kernel

private def box17503_3_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram783_run0.bind (run row17503Orientation.signs 4 0x954354a193814381))).map Grid.toRows)
private def box17503_3_gram783_run8 : Option (Grid 11) := box17503_3_gram783_run8Rows.map Grid.ofRows
private theorem box17503_3_gram783_run8_eq : (box17503_3_gram783_run0.bind (run row17503Orientation.signs 4 0x954354a193814381)) = box17503_3_gram783_run8 := by decide +kernel

private theorem box17503_3_gram783_run : box17503_3_gram777_right.bind (run row17503Orientation.signs 12 0x954354a193814381a94153a891a851a891a451a484a1a371) = box17503_3_gram783_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a193814381a94153a891a851a891a451a484a1a371 box17503_3_gram783_run0_eq (box17503_3_gram783_run8_eq)

private def box17503_3_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram783_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram783_left : Option (Grid 11) := box17503_3_gram783_leftRows.map Grid.ofRows
private theorem box17503_3_gram783_left_eq : splitChild? row17503Orientation.signs box17503_3_gram783_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram783_left := by decide +kernel

private def box17503_3_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram783_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram783_right : Option (Grid 11) := box17503_3_gram783_rightRows.map Grid.ofRows
private theorem box17503_3_gram783_right_eq : splitChild? row17503Orientation.signs box17503_3_gram783_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram783_right := by decide +kernel

private def box17503_3_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram783_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a891a4a94191a8a98595a850a850a1a081))).map Grid.toRows)
private def box17503_3_gram784_run0 : Option (Grid 11) := box17503_3_gram784_run0Rows.map Grid.ofRows
private theorem box17503_3_gram784_run0_eq : (box17503_3_gram783_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a893a891a4a94191a8a98595a850a850a1a081)) = box17503_3_gram784_run0 := by decide +kernel

private def box17503_3_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram784_run0.bind (run row17503Orientation.signs 6 0x905292a1a251903195a893a8))).map Grid.toRows)
private def box17503_3_gram784_run8 : Option (Grid 11) := box17503_3_gram784_run8Rows.map Grid.ofRows
private theorem box17503_3_gram784_run8_eq : (box17503_3_gram784_run0.bind (run row17503Orientation.signs 6 0x905292a1a251903195a893a8)) = box17503_3_gram784_run8 := by decide +kernel

private theorem box17503_3_gram784_run : box17503_3_gram783_left.bind (run row17503Orientation.signs 14 0x905292a1a251903195a893a891a4a94191a8a98595a850a850a1a081) = box17503_3_gram784_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a251903195a893a891a4a94191a8a98595a850a850a1a081 box17503_3_gram784_run0_eq (box17503_3_gram784_run8_eq)

def box17503_3_gram784 : Tree 11 := .close 14 0x905292a1a251903195a893a891a4a94191a8a98595a850a850a1a081
private theorem box17503_3_gram784_checked : box17503_3_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram783_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram784_run (by decide +kernel)

private def box17503_3_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram783_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a985a251503195a853a851a8))).map Grid.toRows)
private def box17503_3_gram785_run0 : Option (Grid 11) := box17503_3_gram785_run0Rows.map Grid.ofRows
private theorem box17503_3_gram785_run0_eq : (box17503_3_gram783_right.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4a94191a8a985a251503195a853a851a8)) = box17503_3_gram785_run0 := by decide +kernel

private def box17503_3_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram785_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4))).map Grid.toRows)
private def box17503_3_gram785_run8 : Option (Grid 11) := box17503_3_gram785_run8Rows.map Grid.ofRows
private theorem box17503_3_gram785_run8_eq : (box17503_3_gram785_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a941903195a891a4)) = box17503_3_gram785_run8 := by decide +kernel

private def box17503_3_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram785_run8.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_3_gram785_run16 : Option (Grid 11) := box17503_3_gram785_run16Rows.map Grid.ofRows
private theorem box17503_3_gram785_run16_eq : (box17503_3_gram785_run8.bind (run row17503Orientation.signs 1 0x9310)) = box17503_3_gram785_run16 := by decide +kernel

private theorem box17503_3_gram785_run : box17503_3_gram783_right.bind (run row17503Orientation.signs 17 0x931093a8905292a1a391a941903195a891a4a94191a8a985a251503195a853a851a8) = box17503_3_gram785_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x931093a8905292a1a391a941903195a891a4a94191a8a985a251503195a853a851a8 box17503_3_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x931093a8905292a1a391a941903195a891a4 box17503_3_gram785_run8_eq (box17503_3_gram785_run16_eq))

def box17503_3_gram785 : Tree 11 := .close 17 0x931093a8905292a1a391a941903195a891a4a94191a8a985a251503195a853a851a8
private theorem box17503_3_gram785_checked : box17503_3_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram783_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram785_run (by decide +kernel)

def box17503_3_gram783 : Tree 11 := .split 12 0x954354a193814381a94153a891a851a891a451a484a1a371 8 10 (-80163107474708) box17503_3_gram784 box17503_3_gram785
private theorem box17503_3_gram783_checked : box17503_3_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram777_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram783_run box17503_3_gram783_left_eq box17503_3_gram783_right_eq box17503_3_gram784_checked box17503_3_gram785_checked

def box17503_3_gram777 : Tree 11 := .split 2 0x84318031 1 10 (131618257127873) box17503_3_gram778 box17503_3_gram783
private theorem box17503_3_gram777_checked : box17503_3_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram761_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram777_run box17503_3_gram777_left_eq box17503_3_gram777_right_eq box17503_3_gram778_checked box17503_3_gram783_checked

def box17503_3_gram761 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram762 box17503_3_gram777
theorem box17503_3_gram761_checked : box17503_3_gram761.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram760_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram761_run box17503_3_gram761_left_eq box17503_3_gram761_right_eq box17503_3_gram762_checked box17503_3_gram777_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
