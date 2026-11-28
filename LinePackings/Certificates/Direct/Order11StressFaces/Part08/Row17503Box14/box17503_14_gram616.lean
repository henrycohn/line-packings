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
private def box17503_14_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram615_left.bind (run row17503Orientation.signs 2 0xa3818031))).map Grid.toRows)
private def box17503_14_gram616_run0 : Option (Grid 11) := box17503_14_gram616_run0Rows.map Grid.ofRows
private theorem box17503_14_gram616_run0_eq : (box17503_14_gram615_left.bind (run row17503Orientation.signs 2 0xa3818031)) = box17503_14_gram616_run0 := by decide +kernel

private theorem box17503_14_gram616_run : box17503_14_gram615_left.bind (run row17503Orientation.signs 2 0xa3818031) = box17503_14_gram616_run0 :=
  box17503_14_gram616_run0_eq

private def box17503_14_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram616_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram616_left : Option (Grid 11) := box17503_14_gram616_leftRows.map Grid.ofRows
private theorem box17503_14_gram616_left_eq : splitChild? row17503Orientation.signs box17503_14_gram616_run0 0 0 1 10 (89710961707705) false = box17503_14_gram616_left := by decide +kernel

private def box17503_14_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram616_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram616_right : Option (Grid 11) := box17503_14_gram616_rightRows.map Grid.ofRows
private theorem box17503_14_gram616_right_eq : splitChild? row17503Orientation.signs box17503_14_gram616_run0 0 0 1 10 (89710961707705) true = box17503_14_gram616_right := by decide +kernel

private def box17503_14_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram616_left.bind (run row17503Orientation.signs 5 0x518353a8a083a381a371))).map Grid.toRows)
private def box17503_14_gram617_run0 : Option (Grid 11) := box17503_14_gram617_run0Rows.map Grid.ofRows
private theorem box17503_14_gram617_run0_eq : (box17503_14_gram616_left.bind (run row17503Orientation.signs 5 0x518353a8a083a381a371)) = box17503_14_gram617_run0 := by decide +kernel

private theorem box17503_14_gram617_run : box17503_14_gram616_left.bind (run row17503Orientation.signs 5 0x518353a8a083a381a371) = box17503_14_gram617_run0 :=
  box17503_14_gram617_run0_eq

private def box17503_14_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram617_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram617_left : Option (Grid 11) := box17503_14_gram617_leftRows.map Grid.ofRows
private theorem box17503_14_gram617_left_eq : splitChild? row17503Orientation.signs box17503_14_gram617_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram617_left := by decide +kernel

private def box17503_14_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram617_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram617_right : Option (Grid 11) := box17503_14_gram617_rightRows.map Grid.ofRows
private theorem box17503_14_gram617_right_eq : splitChild? row17503Orientation.signs box17503_14_gram617_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram617_right := by decide +kernel

private def box17503_14_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram617_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a087708387a175a1a25151a887a3a381a081))).map Grid.toRows)
private def box17503_14_gram618_run0 : Option (Grid 11) := box17503_14_gram618_run0Rows.map Grid.ofRows
private theorem box17503_14_gram618_run0_eq : (box17503_14_gram617_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a087708387a175a1a25151a887a3a381a081)) = box17503_14_gram618_run0 := by decide +kernel

private def box17503_14_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram618_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a087))).map Grid.toRows)
private def box17503_14_gram618_run8 : Option (Grid 11) := box17503_14_gram618_run8Rows.map Grid.ofRows
private theorem box17503_14_gram618_run8_eq : (box17503_14_gram618_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a087)) = box17503_14_gram618_run8 := by decide +kernel

private def box17503_14_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram618_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram618_run16 : Option (Grid 11) := box17503_14_gram618_run16Rows.map Grid.ofRows
private theorem box17503_14_gram618_run16_eq : (box17503_14_gram618_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram618_run16 := by decide +kernel

private theorem box17503_14_gram618_run : box17503_14_gram617_left.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a087708387a175a1a25151a887a3a381a081) = box17503_14_gram618_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a087708387a175a1a25151a887a3a381a081 box17503_14_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a087 box17503_14_gram618_run8_eq (box17503_14_gram618_run16_eq))

private def box17503_14_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram618_run16 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram618_left : Option (Grid 11) := box17503_14_gram618_leftRows.map Grid.ofRows
private theorem box17503_14_gram618_left_eq : splitChild? row17503Orientation.signs box17503_14_gram618_run16 0 0 1 8 (164730420639040) false = box17503_14_gram618_left := by decide +kernel

private def box17503_14_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram618_run16 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram618_right : Option (Grid 11) := box17503_14_gram618_rightRows.map Grid.ofRows
private theorem box17503_14_gram618_right_eq : splitChild? row17503Orientation.signs box17503_14_gram618_run16 0 0 1 8 (164730420639040) true = box17503_14_gram618_right := by decide +kernel

private def box17503_14_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram618_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a0818031))).map Grid.toRows)
private def box17503_14_gram619_run0 : Option (Grid 11) := box17503_14_gram619_run0Rows.map Grid.ofRows
private theorem box17503_14_gram619_run0_eq : (box17503_14_gram618_left.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a0918484a1a0818031)) = box17503_14_gram619_run0 := by decide +kernel

private def box17503_14_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram619_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_14_gram619_run8 : Option (Grid 11) := box17503_14_gram619_run8Rows.map Grid.ofRows
private theorem box17503_14_gram619_run8_eq : (box17503_14_gram619_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_14_gram619_run8 := by decide +kernel

private theorem box17503_14_gram619_run : box17503_14_gram618_left.bind (run row17503Orientation.signs 10 0x927697a192a1a981725121a0918484a1a0818031) = box17503_14_gram619_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a981725121a0918484a1a0818031 box17503_14_gram619_run0_eq (box17503_14_gram619_run8_eq)

def box17503_14_gram619 : Tree 11 := .close 10 0x927697a192a1a981725121a0918484a1a0818031
private theorem box17503_14_gram619_checked : box17503_14_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram618_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram619_run (by decide +kernel)

private def box17503_14_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram618_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8a285918484a1a081803182a0))).map Grid.toRows)
private def box17503_14_gram620_run0 : Option (Grid 11) := box17503_14_gram620_run0Rows.map Grid.ofRows
private theorem box17503_14_gram620_run0_eq : (box17503_14_gram618_right.bind (run row17503Orientation.signs 8 0x927697a192a1a981725121a051a8a285918484a1a081803182a0)) = box17503_14_gram620_run0 := by decide +kernel

private def box17503_14_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram620_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a9817251))).map Grid.toRows)
private def box17503_14_gram620_run8 : Option (Grid 11) := box17503_14_gram620_run8Rows.map Grid.ofRows
private theorem box17503_14_gram620_run8_eq : (box17503_14_gram620_run0.bind (run row17503Orientation.signs 5 0x927697a192a1a9817251)) = box17503_14_gram620_run8 := by decide +kernel

private theorem box17503_14_gram620_run : box17503_14_gram618_right.bind (run row17503Orientation.signs 13 0x927697a192a1a981725121a051a8a285918484a1a081803182a0) = box17503_14_gram620_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a1a981725121a051a8a285918484a1a081803182a0 box17503_14_gram620_run0_eq (box17503_14_gram620_run8_eq)

def box17503_14_gram620 : Tree 11 := .close 13 0x927697a192a1a981725121a051a8a285918484a1a081803182a0
private theorem box17503_14_gram620_checked : box17503_14_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram618_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram620_run (by decide +kernel)

def box17503_14_gram618 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a087708387a175a1a25151a887a3a381a081 1 8 (164730420639040) box17503_14_gram619 box17503_14_gram620
private theorem box17503_14_gram618_checked : box17503_14_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram617_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram618_run box17503_14_gram618_left_eq box17503_14_gram618_right_eq box17503_14_gram619_checked box17503_14_gram620_checked

private def box17503_14_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram617_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a087918387a1a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram621_run0 : Option (Grid 11) := box17503_14_gram621_run0Rows.map Grid.ofRows
private theorem box17503_14_gram621_run0_eq : (box17503_14_gram617_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a087918387a1a25151a8918487a384a1a381a081)) = box17503_14_gram621_run0 := by decide +kernel

private def box17503_14_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram621_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a0879183))).map Grid.toRows)
private def box17503_14_gram621_run8 : Option (Grid 11) := box17503_14_gram621_run8Rows.map Grid.ofRows
private theorem box17503_14_gram621_run8_eq : (box17503_14_gram621_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a0879183)) = box17503_14_gram621_run8 := by decide +kernel

private theorem box17503_14_gram621_run : box17503_14_gram617_right.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a087918387a1a25151a8918487a384a1a381a081) = box17503_14_gram621_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a087918387a1a25151a8918487a384a1a381a081 box17503_14_gram621_run0_eq (box17503_14_gram621_run8_eq)

private def box17503_14_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram621_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram621_left : Option (Grid 11) := box17503_14_gram621_leftRows.map Grid.ofRows
private theorem box17503_14_gram621_left_eq : splitChild? row17503Orientation.signs box17503_14_gram621_run8 0 0 1 8 (164730420639040) false = box17503_14_gram621_left := by decide +kernel

private def box17503_14_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram621_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram621_right : Option (Grid 11) := box17503_14_gram621_rightRows.map Grid.ofRows
private theorem box17503_14_gram621_right_eq : splitChild? row17503Orientation.signs box17503_14_gram621_run8 0 0 1 8 (164730420639040) true = box17503_14_gram621_right := by decide +kernel

private def box17503_14_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram621_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28593849184708387a184a172a1a98197814381a081803182a021a0))).map Grid.toRows)
private def box17503_14_gram622_run0 : Option (Grid 11) := box17503_14_gram622_run0Rows.map Grid.ofRows
private theorem box17503_14_gram622_run0_eq : (box17503_14_gram621_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28593849184708387a184a172a1a98197814381a081803182a021a0)) = box17503_14_gram622_run0 := by decide +kernel

private def box17503_14_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram622_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28593849184708387a184a1))).map Grid.toRows)
private def box17503_14_gram622_run8 : Option (Grid 11) := box17503_14_gram622_run8Rows.map Grid.ofRows
private theorem box17503_14_gram622_run8_eq : (box17503_14_gram622_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a28593849184708387a184a1)) = box17503_14_gram622_run8 := by decide +kernel

private def box17503_14_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram622_run8.bind (run row17503Orientation.signs 4 0x932121a0321021a9))).map Grid.toRows)
private def box17503_14_gram622_run16 : Option (Grid 11) := box17503_14_gram622_run16Rows.map Grid.ofRows
private theorem box17503_14_gram622_run16_eq : (box17503_14_gram622_run8.bind (run row17503Orientation.signs 4 0x932121a0321021a9)) = box17503_14_gram622_run16 := by decide +kernel

private theorem box17503_14_gram622_run : box17503_14_gram621_left.bind (run row17503Orientation.signs 20 0x932121a0321021a9a0879276a28593849184708387a184a172a1a98197814381a081803182a021a0) = box17503_14_gram622_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x932121a0321021a9a0879276a28593849184708387a184a172a1a98197814381a081803182a021a0 box17503_14_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x932121a0321021a9a0879276a28593849184708387a184a1 box17503_14_gram622_run8_eq (box17503_14_gram622_run16_eq))

def box17503_14_gram622 : Tree 11 := .close 20 0x932121a0321021a9a0879276a28593849184708387a184a172a1a98197814381a081803182a021a0
private theorem box17503_14_gram622_checked : box17503_14_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram621_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram622_run (by decide +kernel)

private def box17503_14_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram621_right.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781918484a172a121a0))).map Grid.toRows)
private def box17503_14_gram623_run0 : Option (Grid 11) := box17503_14_gram623_run0Rows.map Grid.ofRows
private theorem box17503_14_gram623_run0_eq : (box17503_14_gram621_right.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781918484a172a121a0)) = box17503_14_gram623_run0 := by decide +kernel

private def box17503_14_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram623_run0.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_14_gram623_run8 : Option (Grid 11) := box17503_14_gram623_run8Rows.map Grid.ofRows
private theorem box17503_14_gram623_run8_eq : (box17503_14_gram623_run0.bind (run row17503Orientation.signs 1 0x9276)) = box17503_14_gram623_run8 := by decide +kernel

private theorem box17503_14_gram623_run : box17503_14_gram621_right.bind (run row17503Orientation.signs 9 0x927697a192a1a9819781918484a172a121a0) = box17503_14_gram623_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x927697a192a1a9819781918484a172a121a0 box17503_14_gram623_run0_eq (box17503_14_gram623_run8_eq)

def box17503_14_gram623 : Tree 11 := .close 9 0x927697a192a1a9819781918484a172a121a0
private theorem box17503_14_gram623_checked : box17503_14_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram621_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram623_run (by decide +kernel)

def box17503_14_gram621 : Tree 11 := .split 14 0xa28582a0a28582a0a087918387a1a25151a8918487a384a1a381a081 1 8 (164730420639040) box17503_14_gram622 box17503_14_gram623
private theorem box17503_14_gram621_checked : box17503_14_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram617_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram621_run box17503_14_gram621_left_eq box17503_14_gram621_right_eq box17503_14_gram622_checked box17503_14_gram623_checked

def box17503_14_gram617 : Tree 11 := .split 5 0x518353a8a083a381a371 8 10 (-89710961707705) box17503_14_gram618 box17503_14_gram621
private theorem box17503_14_gram617_checked : box17503_14_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram616_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram617_run box17503_14_gram617_left_eq box17503_14_gram617_right_eq box17503_14_gram618_checked box17503_14_gram621_checked

private def box17503_14_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram616_right.bind (run row17503Orientation.signs 2 0x51a4a031))).map Grid.toRows)
private def box17503_14_gram624_run0 : Option (Grid 11) := box17503_14_gram624_run0Rows.map Grid.ofRows
private theorem box17503_14_gram624_run0_eq : (box17503_14_gram616_right.bind (run row17503Orientation.signs 2 0x51a4a031)) = box17503_14_gram624_run0 := by decide +kernel

private theorem box17503_14_gram624_run : box17503_14_gram616_right.bind (run row17503Orientation.signs 2 0x51a4a031) = box17503_14_gram624_run0 :=
  box17503_14_gram624_run0_eq

private def box17503_14_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram624_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram624_left : Option (Grid 11) := box17503_14_gram624_leftRows.map Grid.ofRows
private theorem box17503_14_gram624_left_eq : splitChild? row17503Orientation.signs box17503_14_gram624_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram624_left := by decide +kernel

private def box17503_14_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram624_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram624_right : Option (Grid 11) := box17503_14_gram624_rightRows.map Grid.ofRows
private theorem box17503_14_gram624_right_eq : splitChild? row17503Orientation.signs box17503_14_gram624_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram624_right := by decide +kernel

private def box17503_14_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram624_left.bind (run row17503Orientation.signs 6 0x87a187a582a575a1a25151a8))).map Grid.toRows)
private def box17503_14_gram625_run0 : Option (Grid 11) := box17503_14_gram625_run0Rows.map Grid.ofRows
private theorem box17503_14_gram625_run0_eq : (box17503_14_gram624_left.bind (run row17503Orientation.signs 6 0x87a187a582a575a1a25151a8)) = box17503_14_gram625_run0 := by decide +kernel

private theorem box17503_14_gram625_run : box17503_14_gram624_left.bind (run row17503Orientation.signs 6 0x87a187a582a575a1a25151a8) = box17503_14_gram625_run0 :=
  box17503_14_gram625_run0_eq

private def box17503_14_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram625_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram625_left : Option (Grid 11) := box17503_14_gram625_leftRows.map Grid.ofRows
private theorem box17503_14_gram625_left_eq : splitChild? row17503Orientation.signs box17503_14_gram625_run0 0 0 1 8 (164730420639040) false = box17503_14_gram625_left := by decide +kernel

private def box17503_14_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram625_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram625_right : Option (Grid 11) := box17503_14_gram625_rightRows.map Grid.ofRows
private theorem box17503_14_gram625_right_eq : splitChild? row17503Orientation.signs box17503_14_gram625_run0 0 0 1 8 (164730420639040) true = box17503_14_gram625_right := by decide +kernel

private def box17503_14_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram625_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0215051a850a8918484a19381a0818031))).map Grid.toRows)
private def box17503_14_gram626_run0 : Option (Grid 11) := box17503_14_gram626_run0Rows.map Grid.ofRows
private theorem box17503_14_gram626_run0_eq : (box17503_14_gram625_left.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0215051a850a8918484a19381a0818031)) = box17503_14_gram626_run0 := by decide +kernel

private def box17503_14_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram626_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0))).map Grid.toRows)
private def box17503_14_gram626_run8 : Option (Grid 11) := box17503_14_gram626_run8Rows.map Grid.ofRows
private theorem box17503_14_gram626_run8_eq : (box17503_14_gram626_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0)) = box17503_14_gram626_run8 := by decide +kernel

private def box17503_14_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram626_run8.bind (run row17503Orientation.signs 7 0x905295a192a1a92121a09276a285))).map Grid.toRows)
private def box17503_14_gram626_run16 : Option (Grid 11) := box17503_14_gram626_run16Rows.map Grid.ofRows
private theorem box17503_14_gram626_run16_eq : (box17503_14_gram626_run8.bind (run row17503Orientation.signs 7 0x905295a192a1a92121a09276a285)) = box17503_14_gram626_run16 := by decide +kernel

private theorem box17503_14_gram626_run : box17503_14_gram625_left.bind (run row17503Orientation.signs 23 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0215051a850a8918484a19381a0818031) = box17503_14_gram626_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0215051a850a8918484a19381a0818031 box17503_14_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0 box17503_14_gram626_run8_eq (box17503_14_gram626_run16_eq))

def box17503_14_gram626 : Tree 11 := .close 23 0x905295a192a1a92121a09276a285908497a190a1a98140817251903182a0215051a850a8918484a19381a0818031
private theorem box17503_14_gram626_checked : box17503_14_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram626_run (by decide +kernel)

private def box17503_14_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram625_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram627_run0 : Option (Grid 11) := box17503_14_gram627_run0Rows.map Grid.ofRows
private theorem box17503_14_gram627_run0_eq : (box17503_14_gram625_right.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a851a850a89384918484a14381a0818031)) = box17503_14_gram627_run0 := by decide +kernel

private def box17503_14_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram627_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a8))).map Grid.toRows)
private def box17503_14_gram627_run8 : Option (Grid 11) := box17503_14_gram627_run8Rows.map Grid.ofRows
private theorem box17503_14_gram627_run8_eq : (box17503_14_gram627_run0.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a8)) = box17503_14_gram627_run8 := by decide +kernel

private def box17503_14_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram627_run8.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a2859384))).map Grid.toRows)
private def box17503_14_gram627_run16 : Option (Grid 11) := box17503_14_gram627_run16Rows.map Grid.ofRows
private theorem box17503_14_gram627_run16_eq : (box17503_14_gram627_run8.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a2859384)) = box17503_14_gram627_run16 := by decide +kernel

private def box17503_14_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram627_run16.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a0))).map Grid.toRows)
private def box17503_14_gram627_run24 : Option (Grid 11) := box17503_14_gram627_run24Rows.map Grid.ofRows
private theorem box17503_14_gram627_run24_eq : (box17503_14_gram627_run16.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a0)) = box17503_14_gram627_run24 := by decide +kernel

private def box17503_14_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram627_run24.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a1))).map Grid.toRows)
private def box17503_14_gram627_run32 : Option (Grid 11) := box17503_14_gram627_run32Rows.map Grid.ofRows
private theorem box17503_14_gram627_run32_eq : (box17503_14_gram627_run24.bind (run row17503Orientation.signs 8 0x429882a77296927697a192a172a142a1)) = box17503_14_gram627_run32 := by decide +kernel

private theorem box17503_14_gram627_run : box17503_14_gram625_right.bind (run row17503Orientation.signs 40 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a851a850a89384918484a14381a0818031) = box17503_14_gram627_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a851a850a89384918484a14381a0818031 box17503_14_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a8 box17503_14_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a2859384 box17503_14_gram627_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a0 box17503_14_gram627_run24_eq (box17503_14_gram627_run32_eq))))

def box17503_14_gram627 : Tree 11 := .close 40 0x429882a77296927697a192a172a142a121a0a9807296a28591a2905292a182a021a0a2859543425182a0a980a28593849084904354a143814081903182a091a851a850a89384918484a14381a0818031
private theorem box17503_14_gram627_checked : box17503_14_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram627_run (by decide +kernel)

def box17503_14_gram625 : Tree 11 := .split 6 0x87a187a582a575a1a25151a8 1 8 (164730420639040) box17503_14_gram626 box17503_14_gram627
private theorem box17503_14_gram625_checked : box17503_14_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram624_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram625_run box17503_14_gram625_left_eq box17503_14_gram625_right_eq box17503_14_gram626_checked box17503_14_gram627_checked

private def box17503_14_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram624_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8))).map Grid.toRows)
private def box17503_14_gram628_run0 : Option (Grid 11) := box17503_14_gram628_run0Rows.map Grid.ofRows
private theorem box17503_14_gram628_run0_eq : (box17503_14_gram624_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8)) = box17503_14_gram628_run0 := by decide +kernel

private theorem box17503_14_gram628_run : box17503_14_gram624_right.bind (run row17503Orientation.signs 4 0x87a575a1a25151a8) = box17503_14_gram628_run0 :=
  box17503_14_gram628_run0_eq

private def box17503_14_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram628_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram628_left : Option (Grid 11) := box17503_14_gram628_leftRows.map Grid.ofRows
private theorem box17503_14_gram628_left_eq : splitChild? row17503Orientation.signs box17503_14_gram628_run0 0 0 1 8 (164730420639040) false = box17503_14_gram628_left := by decide +kernel

private def box17503_14_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram628_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram628_right : Option (Grid 11) := box17503_14_gram628_rightRows.map Grid.ofRows
private theorem box17503_14_gram628_right_eq : splitChild? row17503Orientation.signs box17503_14_gram628_run0 0 0 1 8 (164730420639040) true = box17503_14_gram628_right := by decide +kernel

private def box17503_14_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram628_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a285728597a175a1a981978182a051a850a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_14_gram629_run0 : Option (Grid 11) := box17503_14_gram629_run0Rows.map Grid.ofRows
private theorem box17503_14_gram629_run0_eq : (box17503_14_gram628_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a285728597a175a1a981978182a051a850a8918487a184a1a0818031)) = box17503_14_gram629_run0 := by decide +kernel

private def box17503_14_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram629_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a285728597a175a1a9819781))).map Grid.toRows)
private def box17503_14_gram629_run8 : Option (Grid 11) := box17503_14_gram629_run8Rows.map Grid.ofRows
private theorem box17503_14_gram629_run8_eq : (box17503_14_gram629_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a285728597a175a1a9819781)) = box17503_14_gram629_run8 := by decide +kernel

private def box17503_14_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram629_run8.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_14_gram629_run16 : Option (Grid 11) := box17503_14_gram629_run16Rows.map Grid.ofRows
private theorem box17503_14_gram629_run16_eq : (box17503_14_gram629_run8.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_14_gram629_run16 := by decide +kernel

private theorem box17503_14_gram629_run : box17503_14_gram628_left.bind (run row17503Orientation.signs 18 0x8051512021a99276a285728597a175a1a981978182a051a850a8918487a184a1a0818031) = box17503_14_gram629_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8051512021a99276a285728597a175a1a981978182a051a850a8918487a184a1a0818031 box17503_14_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a99276a285728597a175a1a9819781 box17503_14_gram629_run8_eq (box17503_14_gram629_run16_eq))

def box17503_14_gram629 : Tree 11 := .close 18 0x8051512021a99276a285728597a175a1a981978182a051a850a8918487a184a1a0818031
private theorem box17503_14_gram629_checked : box17503_14_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram628_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram629_run (by decide +kernel)

private def box17503_14_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram628_right.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_14_gram630_run0 : Option (Grid 11) := box17503_14_gram630_run0Rows.map Grid.ofRows
private theorem box17503_14_gram630_run0_eq : (box17503_14_gram628_right.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031)) = box17503_14_gram630_run0 := by decide +kernel

private def box17503_14_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram630_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a8))).map Grid.toRows)
private def box17503_14_gram630_run8 : Option (Grid 11) := box17503_14_gram630_run8Rows.map Grid.ofRows
private theorem box17503_14_gram630_run8_eq : (box17503_14_gram630_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a8)) = box17503_14_gram630_run8 := by decide +kernel

private def box17503_14_gram630_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram630_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1))).map Grid.toRows)
private def box17503_14_gram630_run16 : Option (Grid 11) := box17503_14_gram630_run16Rows.map Grid.ofRows
private theorem box17503_14_gram630_run16_eq : (box17503_14_gram630_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1)) = box17503_14_gram630_run16 := by decide +kernel

private def box17503_14_gram630_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram630_run16.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a0))).map Grid.toRows)
private def box17503_14_gram630_run24 : Option (Grid 11) := box17503_14_gram630_run24Rows.map Grid.ofRows
private theorem box17503_14_gram630_run24_eq : (box17503_14_gram630_run16.bind (run row17503Orientation.signs 8 0x927697a192a1a940905292a19276a285725182a0)) = box17503_14_gram630_run24 := by decide +kernel

private def box17503_14_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram630_run24.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_14_gram630_run32 : Option (Grid 11) := box17503_14_gram630_run32Rows.map Grid.ofRows
private theorem box17503_14_gram630_run32_eq : (box17503_14_gram630_run24.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_14_gram630_run32 := by decide +kernel

private theorem box17503_14_gram630_run : box17503_14_gram628_right.bind (run row17503Orientation.signs 34 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031) = box17503_14_gram630_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031 box17503_14_gram630_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a8 box17503_14_gram630_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1 box17503_14_gram630_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a940905292a19276a285725182a0 box17503_14_gram630_run24_eq (box17503_14_gram630_run32_eq))))

def box17503_14_gram630 : Tree 11 := .close 34 0x927697a192a1a940905292a19276a285725182a021a0a285954382a0a28575a154a190a1a981938143814081903182a053a891a851a850a89384918484a14381a0818031
private theorem box17503_14_gram630_checked : box17503_14_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram628_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram630_run (by decide +kernel)

def box17503_14_gram628 : Tree 11 := .split 4 0x87a575a1a25151a8 1 8 (164730420639040) box17503_14_gram629 box17503_14_gram630
private theorem box17503_14_gram628_checked : box17503_14_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram624_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram628_run box17503_14_gram628_left_eq box17503_14_gram628_right_eq box17503_14_gram629_checked box17503_14_gram630_checked

def box17503_14_gram624 : Tree 11 := .split 2 0x51a4a031 8 10 (-89710961707705) box17503_14_gram625 box17503_14_gram628
private theorem box17503_14_gram624_checked : box17503_14_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram616_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram624_run box17503_14_gram624_left_eq box17503_14_gram624_right_eq box17503_14_gram625_checked box17503_14_gram628_checked

def box17503_14_gram616 : Tree 11 := .split 2 0xa3818031 1 10 (89710961707705) box17503_14_gram617 box17503_14_gram624
theorem box17503_14_gram616_checked : box17503_14_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram615_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram616_run box17503_14_gram616_left_eq box17503_14_gram616_right_eq box17503_14_gram617_checked box17503_14_gram624_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
