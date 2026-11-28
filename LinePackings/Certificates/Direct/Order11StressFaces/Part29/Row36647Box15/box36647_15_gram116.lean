module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram106_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram116_run0 : Option (Grid 11) := box36647_15_gram116_run0Rows.map Grid.ofRows
private theorem box36647_15_gram116_run0_eq : (box36647_15_gram106_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram116_run0 := by decide +kernel

private theorem box36647_15_gram116_run : box36647_15_gram106_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram116_run0 :=
  box36647_15_gram116_run0_eq

private def box36647_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram116_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram116_left : Option (Grid 11) := box36647_15_gram116_leftRows.map Grid.ofRows
private theorem box36647_15_gram116_left_eq : splitChild? row36647Orientation.signs box36647_15_gram116_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram116_left := by decide +kernel

private def box36647_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram116_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram116_right : Option (Grid 11) := box36647_15_gram116_rightRows.map Grid.ofRows
private theorem box36647_15_gram116_right_eq : splitChild? row36647Orientation.signs box36647_15_gram116_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram116_right := by decide +kernel

private def box36647_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram116_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_15_gram117_run0 : Option (Grid 11) := box36647_15_gram117_run0Rows.map Grid.ofRows
private theorem box36647_15_gram117_run0_eq : (box36647_15_gram116_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram117_run0 := by decide +kernel

private theorem box36647_15_gram117_run : box36647_15_gram116_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram117_run0 :=
  box36647_15_gram117_run0_eq

private def box36647_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram117_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram117_left : Option (Grid 11) := box36647_15_gram117_leftRows.map Grid.ofRows
private theorem box36647_15_gram117_left_eq : splitChild? row36647Orientation.signs box36647_15_gram117_run0 0 0 5 6 (90587810997658) false = box36647_15_gram117_left := by decide +kernel

private def box36647_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram117_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram117_right : Option (Grid 11) := box36647_15_gram117_rightRows.map Grid.ofRows
private theorem box36647_15_gram117_right_eq : splitChild? row36647Orientation.signs box36647_15_gram117_run0 0 0 5 6 (90587810997658) true = box36647_15_gram117_right := by decide +kernel

private def box36647_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram117_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6a265))).map Grid.toRows)
private def box36647_15_gram118_run0 : Option (Grid 11) := box36647_15_gram118_run0Rows.map Grid.ofRows
private theorem box36647_15_gram118_run0_eq : (box36647_15_gram117_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6a265)) = box36647_15_gram118_run0 := by decide +kernel

private def box36647_15_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram118_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram118_run8 : Option (Grid 11) := box36647_15_gram118_run8Rows.map Grid.ofRows
private theorem box36647_15_gram118_run8_eq : (box36647_15_gram118_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram118_run8 := by decide +kernel

private theorem box36647_15_gram118_run : box36647_15_gram117_left.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a6865485a6865485a6a265) = box36647_15_gram118_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a6a265 box36647_15_gram118_run0_eq (box36647_15_gram118_run8_eq)

private def box36647_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram118_run8 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram118_left : Option (Grid 11) := box36647_15_gram118_leftRows.map Grid.ofRows
private theorem box36647_15_gram118_left_eq : splitChild? row36647Orientation.signs box36647_15_gram118_run8 0 0 4 5 (47612569446528) false = box36647_15_gram118_left := by decide +kernel

private def box36647_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram118_run8 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram118_right : Option (Grid 11) := box36647_15_gram118_rightRows.map Grid.ofRows
private theorem box36647_15_gram118_right_eq : splitChild? row36647Orientation.signs box36647_15_gram118_run8 0 0 4 5 (47612569446528) true = box36647_15_gram118_right := by decide +kernel

private def box36647_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram118_left.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6725481544051502185a642a681a67495a4654265a16521659564856486546154))).map Grid.toRows)
private def box36647_15_gram119_run0 : Option (Grid 11) := box36647_15_gram119_run0Rows.map Grid.ofRows
private theorem box36647_15_gram119_run0_eq : (box36647_15_gram118_left.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6725481544051502185a642a681a67495a4654265a16521659564856486546154)) = box36647_15_gram119_run0 := by decide +kernel

private def box36647_15_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram119_run0.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6725481544051502185a642a681a67495))).map Grid.toRows)
private def box36647_15_gram119_run8 : Option (Grid 11) := box36647_15_gram119_run8Rows.map Grid.ofRows
private theorem box36647_15_gram119_run8_eq : (box36647_15_gram119_run0.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6725481544051502185a642a681a67495)) = box36647_15_gram119_run8 := by decide +kernel

private def box36647_15_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram119_run8.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6))).map Grid.toRows)
private def box36647_15_gram119_run16 : Option (Grid 11) := box36647_15_gram119_run16Rows.map Grid.ofRows
private theorem box36647_15_gram119_run16_eq : (box36647_15_gram119_run8.bind (run row36647Orientation.signs 8 0x957474517120715470838742804182a6)) = box36647_15_gram119_run16 := by decide +kernel

private theorem box36647_15_gram119_run : box36647_15_gram118_left.bind (run row36647Orientation.signs 24 0x957474517120715470838742804182a6725481544051502185a642a681a67495a4654265a16521659564856486546154) = box36647_15_gram119_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x957474517120715470838742804182a6725481544051502185a642a681a67495a4654265a16521659564856486546154 box36647_15_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x957474517120715470838742804182a6725481544051502185a642a681a67495 box36647_15_gram119_run8_eq (box36647_15_gram119_run16_eq))

def box36647_15_gram119 : Tree 11 := .close 24 0x957474517120715470838742804182a6725481544051502185a642a681a67495a4654265a16521659564856486546154
private theorem box36647_15_gram119_checked : box36647_15_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram119_run (by decide +kernel)

private def box36647_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram118_right.bind (run row36647Orientation.signs 8 0x70838742804182a681a6819486549254725491544051502185a642a67495a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram120_run0 : Option (Grid 11) := box36647_15_gram120_run0Rows.map Grid.ofRows
private theorem box36647_15_gram120_run0_eq : (box36647_15_gram118_right.bind (run row36647Orientation.signs 8 0x70838742804182a681a6819486549254725491544051502185a642a67495a4654265a1652165956486546154)) = box36647_15_gram120_run0 := by decide +kernel

private def box36647_15_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram120_run0.bind (run row36647Orientation.signs 8 0x70838742804182a681a6819486549254725491544051502185a642a6))).map Grid.toRows)
private def box36647_15_gram120_run8 : Option (Grid 11) := box36647_15_gram120_run8Rows.map Grid.ofRows
private theorem box36647_15_gram120_run8_eq : (box36647_15_gram120_run0.bind (run row36647Orientation.signs 8 0x70838742804182a681a6819486549254725491544051502185a642a6)) = box36647_15_gram120_run8 := by decide +kernel

private def box36647_15_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram120_run8.bind (run row36647Orientation.signs 6 0x70838742804182a681a68194))).map Grid.toRows)
private def box36647_15_gram120_run16 : Option (Grid 11) := box36647_15_gram120_run16Rows.map Grid.ofRows
private theorem box36647_15_gram120_run16_eq : (box36647_15_gram120_run8.bind (run row36647Orientation.signs 6 0x70838742804182a681a68194)) = box36647_15_gram120_run16 := by decide +kernel

private theorem box36647_15_gram120_run : box36647_15_gram118_right.bind (run row36647Orientation.signs 22 0x70838742804182a681a6819486549254725491544051502185a642a67495a4654265a1652165956486546154) = box36647_15_gram120_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x70838742804182a681a6819486549254725491544051502185a642a67495a4654265a1652165956486546154 box36647_15_gram120_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x70838742804182a681a6819486549254725491544051502185a642a6 box36647_15_gram120_run8_eq (box36647_15_gram120_run16_eq))

private def box36647_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram120_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram120_left : Option (Grid 11) := box36647_15_gram120_leftRows.map Grid.ofRows
private theorem box36647_15_gram120_left_eq : splitChild? row36647Orientation.signs box36647_15_gram120_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram120_left := by decide +kernel

private def box36647_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram120_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram120_right : Option (Grid 11) := box36647_15_gram120_rightRows.map Grid.ofRows
private theorem box36647_15_gram120_right_eq : splitChild? row36647Orientation.signs box36647_15_gram120_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram120_right := by decide +kernel

private def box36647_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram120_left.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a681a67495a46586949564725474923270))).map Grid.toRows)
private def box36647_15_gram121_run0 : Option (Grid 11) := box36647_15_gram121_run0Rows.map Grid.ofRows
private theorem box36647_15_gram121_run0_eq : (box36647_15_gram120_left.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a681a67495a46586949564725474923270)) = box36647_15_gram121_run0 := by decide +kernel

private def box36647_15_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram121_run0.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a6))).map Grid.toRows)
private def box36647_15_gram121_run8 : Option (Grid 11) := box36647_15_gram121_run8Rows.map Grid.ofRows
private theorem box36647_15_gram121_run8_eq : (box36647_15_gram121_run0.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a6)) = box36647_15_gram121_run8 := by decide +kernel

private def box36647_15_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram121_run8.bind (run row36647Orientation.signs 4 0x3210318432747254))).map Grid.toRows)
private def box36647_15_gram121_run16 : Option (Grid 11) := box36647_15_gram121_run16Rows.map Grid.ofRows
private theorem box36647_15_gram121_run16_eq : (box36647_15_gram121_run8.bind (run row36647Orientation.signs 4 0x3210318432747254)) = box36647_15_gram121_run16 := by decide +kernel

private theorem box36647_15_gram121_run : box36647_15_gram120_left.bind (run row36647Orientation.signs 20 0x3210318432747254815443824372312043a885a682a642a681a67495a46586949564725474923270) = box36647_15_gram121_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x3210318432747254815443824372312043a885a682a642a681a67495a46586949564725474923270 box36647_15_gram121_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x3210318432747254815443824372312043a885a682a642a6 box36647_15_gram121_run8_eq (box36647_15_gram121_run16_eq))

def box36647_15_gram121 : Tree 11 := .close 20 0x3210318432747254815443824372312043a885a682a642a681a67495a46586949564725474923270
private theorem box36647_15_gram121_checked : box36647_15_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram120_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram121_run (by decide +kernel)

private def box36647_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram120_right.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a67495a4654265956485648654))).map Grid.toRows)
private def box36647_15_gram122_run0 : Option (Grid 11) := box36647_15_gram122_run0Rows.map Grid.ofRows
private theorem box36647_15_gram122_run0_eq : (box36647_15_gram120_right.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a682a642a67495a4654265956485648654)) = box36647_15_gram122_run0 := by decide +kernel

private def box36647_15_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram122_run0.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a6))).map Grid.toRows)
private def box36647_15_gram122_run8 : Option (Grid 11) := box36647_15_gram122_run8Rows.map Grid.ofRows
private theorem box36647_15_gram122_run8_eq : (box36647_15_gram122_run0.bind (run row36647Orientation.signs 8 0x3210318432747254815443824372312043a885a6)) = box36647_15_gram122_run8 := by decide +kernel

private def box36647_15_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram122_run8.bind (run row36647Orientation.signs 2 0x32103184))).map Grid.toRows)
private def box36647_15_gram122_run16 : Option (Grid 11) := box36647_15_gram122_run16Rows.map Grid.ofRows
private theorem box36647_15_gram122_run16_eq : (box36647_15_gram122_run8.bind (run row36647Orientation.signs 2 0x32103184)) = box36647_15_gram122_run16 := by decide +kernel

private theorem box36647_15_gram122_run : box36647_15_gram120_right.bind (run row36647Orientation.signs 18 0x3210318432747254815443824372312043a885a682a642a67495a4654265956485648654) = box36647_15_gram122_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x3210318432747254815443824372312043a885a682a642a67495a4654265956485648654 box36647_15_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x3210318432747254815443824372312043a885a6 box36647_15_gram122_run8_eq (box36647_15_gram122_run16_eq))

def box36647_15_gram122 : Tree 11 := .close 18 0x3210318432747254815443824372312043a885a682a642a67495a4654265956485648654
private theorem box36647_15_gram122_checked : box36647_15_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram122_run (by decide +kernel)

def box36647_15_gram120 : Tree 11 := .split 22 0x70838742804182a681a6819486549254725491544051502185a642a67495a4654265a1652165956486546154 4 6 (-194956254764688) box36647_15_gram121 box36647_15_gram122
private theorem box36647_15_gram120_checked : box36647_15_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram118_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram120_run box36647_15_gram120_left_eq box36647_15_gram120_right_eq box36647_15_gram121_checked box36647_15_gram122_checked

def box36647_15_gram118 : Tree 11 := .split 10 0x85a6865485a6865485a6865485a6865485a6a265 4 5 (47612569446528) box36647_15_gram119 box36647_15_gram120
private theorem box36647_15_gram118_checked : box36647_15_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram118_run box36647_15_gram118_left_eq box36647_15_gram118_right_eq box36647_15_gram119_checked box36647_15_gram120_checked

private def box36647_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram117_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6a2656152))).map Grid.toRows)
private def box36647_15_gram123_run0 : Option (Grid 11) := box36647_15_gram123_run0Rows.map Grid.ofRows
private theorem box36647_15_gram123_run0_eq : (box36647_15_gram117_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6a2656152)) = box36647_15_gram123_run0 := by decide +kernel

private def box36647_15_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram123_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram123_run8 : Option (Grid 11) := box36647_15_gram123_run8Rows.map Grid.ofRows
private theorem box36647_15_gram123_run8_eq : (box36647_15_gram123_run0.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_15_gram123_run8 := by decide +kernel

private theorem box36647_15_gram123_run : box36647_15_gram117_right.bind (run row36647Orientation.signs 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6a2656152) = box36647_15_gram123_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6a2656152 box36647_15_gram123_run0_eq (box36647_15_gram123_run8_eq)

private def box36647_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram123_run8 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram123_left : Option (Grid 11) := box36647_15_gram123_leftRows.map Grid.ofRows
private theorem box36647_15_gram123_left_eq : splitChild? row36647Orientation.signs box36647_15_gram123_run8 0 0 4 5 (47612569446528) false = box36647_15_gram123_left := by decide +kernel

private def box36647_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram123_run8 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram123_right : Option (Grid 11) := box36647_15_gram123_rightRows.map Grid.ofRows
private theorem box36647_15_gram123_right_eq : splitChild? row36647Orientation.signs box36647_15_gram123_run8 0 0 4 5 (47612569446528) true = box36647_15_gram123_right := by decide +kernel

private def box36647_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram123_left.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a67495a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram124_run0 : Option (Grid 11) := box36647_15_gram124_run0Rows.map Grid.ofRows
private theorem box36647_15_gram124_run0_eq : (box36647_15_gram123_left.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a67495a4654265a1652165956486546154)) = box36647_15_gram124_run0 := by decide +kernel

private def box36647_15_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run0.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a6))).map Grid.toRows)
private def box36647_15_gram124_run8 : Option (Grid 11) := box36647_15_gram124_run8Rows.map Grid.ofRows
private theorem box36647_15_gram124_run8_eq : (box36647_15_gram124_run0.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a6)) = box36647_15_gram124_run8 := by decide +kernel

private def box36647_15_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run8.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a6819486547254))).map Grid.toRows)
private def box36647_15_gram124_run16 : Option (Grid 11) := box36647_15_gram124_run16Rows.map Grid.ofRows
private theorem box36647_15_gram124_run16_eq : (box36647_15_gram124_run8.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a6819486547254)) = box36647_15_gram124_run16 := by decide +kernel

private def box36647_15_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run16.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a68654815470838742))).map Grid.toRows)
private def box36647_15_gram124_run24 : Option (Grid 11) := box36647_15_gram124_run24Rows.map Grid.ofRows
private theorem box36647_15_gram124_run24_eq : (box36647_15_gram124_run16.bind (run row36647Orientation.signs 8 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a68654815470838742)) = box36647_15_gram124_run24 := by decide +kernel

private def box36647_15_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run24.bind (run row36647Orientation.signs 8 0x1076607571657694765470838073605287425042745180417041504171207495957472547154708340728742))).map Grid.toRows)
private def box36647_15_gram124_run32 : Option (Grid 11) := box36647_15_gram124_run32Rows.map Grid.ofRows
private theorem box36647_15_gram124_run32_eq : (box36647_15_gram124_run24.bind (run row36647Orientation.signs 8 0x1076607571657694765470838073605287425042745180417041504171207495957472547154708340728742)) = box36647_15_gram124_run32 := by decide +kernel

private def box36647_15_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run32.bind (run row36647Orientation.signs 8 0x10766075716576947654708380736052874250427451804170415041))).map Grid.toRows)
private def box36647_15_gram124_run40 : Option (Grid 11) := box36647_15_gram124_run40Rows.map Grid.ofRows
private theorem box36647_15_gram124_run40_eq : (box36647_15_gram124_run32.bind (run row36647Orientation.signs 8 0x10766075716576947654708380736052874250427451804170415041)) = box36647_15_gram124_run40 := by decide +kernel

private def box36647_15_gram124_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram124_run40.bind (run row36647Orientation.signs 6 0x107660757165769476547083))).map Grid.toRows)
private def box36647_15_gram124_run48 : Option (Grid 11) := box36647_15_gram124_run48Rows.map Grid.ofRows
private theorem box36647_15_gram124_run48_eq : (box36647_15_gram124_run40.bind (run row36647Orientation.signs 6 0x107660757165769476547083)) = box36647_15_gram124_run48 := by decide +kernel

private theorem box36647_15_gram124_run : box36647_15_gram123_left.bind (run row36647Orientation.signs 54 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a67495a4654265a1652165956486546154) = box36647_15_gram124_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a67495a4654265a1652165956486546154 box36647_15_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a6 box36647_15_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a6819486547254 box36647_15_gram124_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a68654815470838742 box36647_15_gram124_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x1076607571657694765470838073605287425042745180417041504171207495957472547154708340728742 box36647_15_gram124_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x10766075716576947654708380736052874250427451804170415041 box36647_15_gram124_run40_eq (box36647_15_gram124_run48_eq))))))

def box36647_15_gram124 : Tree 11 := .close 54 0x107660757165769476547083807360528742504274518041704150417120749595747254715470834072874274518041712082a6865481547083874240518041502185a682a68194865472549154815421544051502185a642a681a67495a4654265a1652165956486546154
private theorem box36647_15_gram124_checked : box36647_15_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram124_run (by decide +kernel)

private def box36647_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram123_right.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a681a67495a465a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram125_run0 : Option (Grid 11) := box36647_15_gram125_run0Rows.map Grid.ofRows
private theorem box36647_15_gram125_run0_eq : (box36647_15_gram123_right.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a681a67495a465a1652165956486546154)) = box36647_15_gram125_run0 := by decide +kernel

private def box36647_15_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run0.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a6))).map Grid.toRows)
private def box36647_15_gram125_run8 : Option (Grid 11) := box36647_15_gram125_run8Rows.map Grid.ofRows
private theorem box36647_15_gram125_run8_eq : (box36647_15_gram125_run0.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a6)) = box36647_15_gram125_run8 := by decide +kernel

private def box36647_15_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run8.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a670838742))).map Grid.toRows)
private def box36647_15_gram125_run16 : Option (Grid 11) := box36647_15_gram125_run16Rows.map Grid.ofRows
private theorem box36647_15_gram125_run16_eq : (box36647_15_gram125_run8.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a670838742)) = box36647_15_gram125_run16 := by decide +kernel

private def box36647_15_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run16.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a7617451712076947254715470838742745180417120))).map Grid.toRows)
private def box36647_15_gram125_run24 : Option (Grid 11) := box36647_15_gram125_run24Rows.map Grid.ofRows
private theorem box36647_15_gram125_run24_eq : (box36647_15_gram125_run16.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a7617451712076947254715470838742745180417120)) = box36647_15_gram125_run24 := by decide +kernel

private def box36647_15_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run24.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120))).map Grid.toRows)
private def box36647_15_gram125_run32 : Option (Grid 11) := box36647_15_gram125_run32Rows.map Grid.ofRows
private theorem box36647_15_gram125_run32_eq : (box36647_15_gram125_run24.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120)) = box36647_15_gram125_run32 := by decide +kernel

private def box36647_15_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run32.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a7657465))).map Grid.toRows)
private def box36647_15_gram125_run40 : Option (Grid 11) := box36647_15_gram125_run40Rows.map Grid.ofRows
private theorem box36647_15_gram125_run40_eq : (box36647_15_gram125_run32.bind (run row36647Orientation.signs 8 0x807387428041704142a672a57495a475a7657465)) = box36647_15_gram125_run40 := by decide +kernel

private def box36647_15_gram125_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram125_run40.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_15_gram125_run48 : Option (Grid 11) := box36647_15_gram125_run48Rows.map Grid.ofRows
private theorem box36647_15_gram125_run48_eq : (box36647_15_gram125_run40.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_15_gram125_run48 := by decide +kernel

private theorem box36647_15_gram125_run : box36647_15_gram123_right.bind (run row36647Orientation.signs 50 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a681a67495a465a1652165956486546154) = box36647_15_gram125_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a681a67495a465a1652165956486546154 box36647_15_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a6 box36647_15_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a670838742 box36647_15_gram125_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x807387428041704142a672a57495a475a765746571657694957476544072a7617451712076947254715470838742745180417120 box36647_15_gram125_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120 box36647_15_gram125_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x807387428041704142a672a57495a475a7657465 box36647_15_gram125_run40_eq (box36647_15_gram125_run48_eq))))))

def box36647_15_gram125 : Tree 11 := .close 50 0x807387428041704142a672a57495a475a765746571657694957476544072a76174517120769472547154708387427451804171207254815440727451712085a67083874280417254815421544051502182a642a681a67495a465a1652165956486546154
private theorem box36647_15_gram125_checked : box36647_15_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram125_run (by decide +kernel)

def box36647_15_gram123 : Tree 11 := .split 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6a2656152 4 5 (47612569446528) box36647_15_gram124 box36647_15_gram125
private theorem box36647_15_gram123_checked : box36647_15_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram123_run box36647_15_gram123_left_eq box36647_15_gram123_right_eq box36647_15_gram124_checked box36647_15_gram125_checked

def box36647_15_gram117 : Tree 11 := .split 1 0x8694 5 6 (90587810997658) box36647_15_gram118 box36647_15_gram123
private theorem box36647_15_gram117_checked : box36647_15_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram116_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram117_run box36647_15_gram117_left_eq box36647_15_gram117_right_eq box36647_15_gram118_checked box36647_15_gram123_checked

private def box36647_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram116_right.bind (run row36647Orientation.signs 3 0x502121656154))).map Grid.toRows)
private def box36647_15_gram126_run0 : Option (Grid 11) := box36647_15_gram126_run0Rows.map Grid.ofRows
private theorem box36647_15_gram126_run0_eq : (box36647_15_gram116_right.bind (run row36647Orientation.signs 3 0x502121656154)) = box36647_15_gram126_run0 := by decide +kernel

private theorem box36647_15_gram126_run : box36647_15_gram116_right.bind (run row36647Orientation.signs 3 0x502121656154) = box36647_15_gram126_run0 :=
  box36647_15_gram126_run0_eq

private def box36647_15_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram126_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram126_left : Option (Grid 11) := box36647_15_gram126_leftRows.map Grid.ofRows
private theorem box36647_15_gram126_left_eq : splitChild? row36647Orientation.signs box36647_15_gram126_run0 0 0 5 6 (90587810997658) false = box36647_15_gram126_left := by decide +kernel

private def box36647_15_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram126_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram126_right : Option (Grid 11) := box36647_15_gram126_rightRows.map Grid.ofRows
private theorem box36647_15_gram126_right_eq : splitChild? row36647Orientation.signs box36647_15_gram126_run0 0 0 5 6 (90587810997658) true = box36647_15_gram126_right := by decide +kernel

private def box36647_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram126_left.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465a2654265a16521659564615461526052))).map Grid.toRows)
private def box36647_15_gram127_run0 : Option (Grid 11) := box36647_15_gram127_run0Rows.map Grid.ofRows
private theorem box36647_15_gram127_run0_eq : (box36647_15_gram126_left.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465a2654265a16521659564615461526052)) = box36647_15_gram127_run0 := by decide +kernel

private def box36647_15_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run0.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465))).map Grid.toRows)
private def box36647_15_gram127_run8 : Option (Grid 11) := box36647_15_gram127_run8Rows.map Grid.ofRows
private theorem box36647_15_gram127_run8_eq : (box36647_15_gram127_run0.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465)) = box36647_15_gram127_run8 := by decide +kernel

private def box36647_15_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run8.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a964))).map Grid.toRows)
private def box36647_15_gram127_run16 : Option (Grid 11) := box36647_15_gram127_run16Rows.map Grid.ofRows
private theorem box36647_15_gram127_run16_eq : (box36647_15_gram127_run8.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a964)) = box36647_15_gram127_run16 := by decide +kernel

private def box36647_15_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run16.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9))).map Grid.toRows)
private def box36647_15_gram127_run24 : Option (Grid 11) := box36647_15_gram127_run24Rows.map Grid.ofRows
private theorem box36647_15_gram127_run24_eq : (box36647_15_gram127_run16.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9)) = box36647_15_gram127_run24 := by decide +kernel

private def box36647_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run24.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273))).map Grid.toRows)
private def box36647_15_gram127_run32 : Option (Grid 11) := box36647_15_gram127_run32Rows.map Grid.ofRows
private theorem box36647_15_gram127_run32_eq : (box36647_15_gram127_run24.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273)) = box36647_15_gram127_run32 := by decide +kernel

private def box36647_15_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run32.bind (run row36647Orientation.signs 8 0x539770838273749243828742934232707083827343828742327072547083827374928742327072547083827387423270708382737492874232707254708382737492874232707254))).map Grid.toRows)
private def box36647_15_gram127_run40 : Option (Grid 11) := box36647_15_gram127_run40Rows.map Grid.ofRows
private theorem box36647_15_gram127_run40_eq : (box36647_15_gram127_run32.bind (run row36647Orientation.signs 8 0x539770838273749243828742934232707083827343828742327072547083827374928742327072547083827387423270708382737492874232707254708382737492874232707254)) = box36647_15_gram127_run40 := by decide +kernel

private def box36647_15_gram127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run40.bind (run row36647Orientation.signs 8 0x5397708382737492438287429342327070838273438287423270725470838273749287423270725470838273874232707083827374928742))).map Grid.toRows)
private def box36647_15_gram127_run48 : Option (Grid 11) := box36647_15_gram127_run48Rows.map Grid.ofRows
private theorem box36647_15_gram127_run48_eq : (box36647_15_gram127_run40.bind (run row36647Orientation.signs 8 0x5397708382737492438287429342327070838273438287423270725470838273749287423270725470838273874232707083827374928742)) = box36647_15_gram127_run48 := by decide +kernel

private def box36647_15_gram127_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run48.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254))).map Grid.toRows)
private def box36647_15_gram127_run56 : Option (Grid 11) := box36647_15_gram127_run56Rows.map Grid.ofRows
private theorem box36647_15_gram127_run56_eq : (box36647_15_gram127_run48.bind (run row36647Orientation.signs 8 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254)) = box36647_15_gram127_run56 := by decide +kernel

private def box36647_15_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run56.bind (run row36647Orientation.signs 8 0x539770838273749243828742934232707083827343828742))).map Grid.toRows)
private def box36647_15_gram127_run64 : Option (Grid 11) := box36647_15_gram127_run64Rows.map Grid.ofRows
private theorem box36647_15_gram127_run64_eq : (box36647_15_gram127_run56.bind (run row36647Orientation.signs 8 0x539770838273749243828742934232707083827343828742)) = box36647_15_gram127_run64 := by decide +kernel

private def box36647_15_gram127_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_run64.bind (run row36647Orientation.signs 4 0x5397708382737492))).map Grid.toRows)
private def box36647_15_gram127_run72 : Option (Grid 11) := box36647_15_gram127_run72Rows.map Grid.ofRows
private theorem box36647_15_gram127_run72_eq : (box36647_15_gram127_run64.bind (run row36647Orientation.signs 4 0x5397708382737492)) = box36647_15_gram127_run72 := by decide +kernel

private theorem box36647_15_gram127_run : box36647_15_gram126_left.bind (run row36647Orientation.signs 76 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465a2654265a16521659564615461526052) = box36647_15_gram127_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465a2654265a16521659564615461526052 box36647_15_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465 box36647_15_gram127_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a964 box36647_15_gram127_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9 box36647_15_gram127_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273 box36647_15_gram127_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x539770838273749243828742934232707083827343828742327072547083827374928742327072547083827387423270708382737492874232707254708382737492874232707254 box36647_15_gram127_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x5397708382737492438287429342327070838273438287423270725470838273749287423270725470838273874232707083827374928742 box36647_15_gram127_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254 box36647_15_gram127_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x539770838273749243828742934232707083827343828742 box36647_15_gram127_run64_eq (box36647_15_gram127_run72_eq)))))))))

private def box36647_15_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram127_run72 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram127_left : Option (Grid 11) := box36647_15_gram127_leftRows.map Grid.ofRows
private theorem box36647_15_gram127_left_eq : splitChild? row36647Orientation.signs box36647_15_gram127_run72 0 0 4 5 (47612569446528) false = box36647_15_gram127_left := by decide +kernel

private def box36647_15_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram127_run72 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram127_right : Option (Grid 11) := box36647_15_gram127_rightRows.map Grid.ofRows
private theorem box36647_15_gram127_right_eq : splitChild? row36647Orientation.signs box36647_15_gram127_run72 0 0 4 5 (47612569446528) true = box36647_15_gram127_right := by decide +kernel

private def box36647_15_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_left.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a95397749542659564935492547254325470838273749243828742534242513270))).map Grid.toRows)
private def box36647_15_gram128_run0 : Option (Grid 11) := box36647_15_gram128_run0Rows.map Grid.ofRows
private theorem box36647_15_gram128_run0_eq : (box36647_15_gram127_left.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a95397749542659564935492547254325470838273749243828742534242513270)) = box36647_15_gram128_run0 := by decide +kernel

private def box36647_15_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram128_run0.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a953977495426595649354925472543254))).map Grid.toRows)
private def box36647_15_gram128_run8 : Option (Grid 11) := box36647_15_gram128_run8Rows.map Grid.ofRows
private theorem box36647_15_gram128_run8_eq : (box36647_15_gram128_run0.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a953977495426595649354925472543254)) = box36647_15_gram128_run8 := by decide +kernel

private def box36647_15_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram128_run8.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a9))).map Grid.toRows)
private def box36647_15_gram128_run16 : Option (Grid 11) := box36647_15_gram128_run16Rows.map Grid.ofRows
private theorem box36647_15_gram128_run16_eq : (box36647_15_gram128_run8.bind (run row36647Orientation.signs 8 0x4351312032105397327493547254215474924382437253423270312082a9)) = box36647_15_gram128_run16 := by decide +kernel

private def box36647_15_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram128_run16.bind (run row36647Orientation.signs 7 0x4351312032105397327493547254))).map Grid.toRows)
private def box36647_15_gram128_run24 : Option (Grid 11) := box36647_15_gram128_run24Rows.map Grid.ofRows
private theorem box36647_15_gram128_run24_eq : (box36647_15_gram128_run16.bind (run row36647Orientation.signs 7 0x4351312032105397327493547254)) = box36647_15_gram128_run24 := by decide +kernel

private theorem box36647_15_gram128_run : box36647_15_gram127_left.bind (run row36647Orientation.signs 31 0x4351312032105397327493547254215474924382437253423270312082a95397749542659564935492547254325470838273749243828742534242513270) = box36647_15_gram128_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x4351312032105397327493547254215474924382437253423270312082a95397749542659564935492547254325470838273749243828742534242513270 box36647_15_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x4351312032105397327493547254215474924382437253423270312082a953977495426595649354925472543254 box36647_15_gram128_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x4351312032105397327493547254215474924382437253423270312082a9 box36647_15_gram128_run16_eq (box36647_15_gram128_run24_eq)))

def box36647_15_gram128 : Tree 11 := .close 31 0x4351312032105397327493547254215474924382437253423270312082a95397749542659564935492547254325470838273749243828742534242513270
private theorem box36647_15_gram128_checked : box36647_15_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram128_run (by decide +kernel)

private def box36647_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram127_right.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254725491547154615470838273749243824372a452984287425342425140513270))).map Grid.toRows)
private def box36647_15_gram129_run0 : Option (Grid 11) := box36647_15_gram129_run0Rows.map Grid.ofRows
private theorem box36647_15_gram129_run0_eq : (box36647_15_gram127_right.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254725491547154615470838273749243824372a452984287425342425140513270)) = box36647_15_gram129_run0 := by decide +kernel

private def box36647_15_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run0.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a96495649354925472549154715461547083827374924382))).map Grid.toRows)
private def box36647_15_gram129_run8 : Option (Grid 11) := box36647_15_gram129_run8Rows.map Grid.ofRows
private theorem box36647_15_gram129_run8_eq : (box36647_15_gram129_run0.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a96495649354925472549154715461547083827374924382)) = box36647_15_gram129_run8 := by decide +kernel

private def box36647_15_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run8.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254))).map Grid.toRows)
private def box36647_15_gram129_run16 : Option (Grid 11) := box36647_15_gram129_run16Rows.map Grid.ofRows
private theorem box36647_15_gram129_run16_eq : (box36647_15_gram129_run8.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254)) = box36647_15_gram129_run16 := by decide +kernel

private def box36647_15_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run16.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397))).map Grid.toRows)
private def box36647_15_gram129_run24 : Option (Grid 11) := box36647_15_gram129_run24Rows.map Grid.ofRows
private theorem box36647_15_gram129_run24_eq : (box36647_15_gram129_run16.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397)) = box36647_15_gram129_run24 := by decide +kernel

private def box36647_15_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run24.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a052405298428742))).map Grid.toRows)
private def box36647_15_gram129_run32 : Option (Grid 11) := box36647_15_gram129_run32Rows.map Grid.ofRows
private theorem box36647_15_gram129_run32_eq : (box36647_15_gram129_run24.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a052405298428742)) = box36647_15_gram129_run32 := by decide +kernel

private def box36647_15_gram129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run32.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382))).map Grid.toRows)
private def box36647_15_gram129_run40 : Option (Grid 11) := box36647_15_gram129_run40Rows.map Grid.ofRows
private theorem box36647_15_gram129_run40_eq : (box36647_15_gram129_run32.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382)) = box36647_15_gram129_run40 := by decide +kernel

private def box36647_15_gram129_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram129_run40.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a964))).map Grid.toRows)
private def box36647_15_gram129_run48 : Option (Grid 11) := box36647_15_gram129_run48Rows.map Grid.ofRows
private theorem box36647_15_gram129_run48_eq : (box36647_15_gram129_run40.bind (run row36647Orientation.signs 8 0x8230321082a980a9a098a0843274a964)) = box36647_15_gram129_run48 := by decide +kernel

private theorem box36647_15_gram129_run : box36647_15_gram127_right.bind (run row36647Orientation.signs 56 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254725491547154615470838273749243824372a452984287425342425140513270) = box36647_15_gram129_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254725491547154615470838273749243824372a452984287425342425140513270 box36647_15_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a96495649354925472549154715461547083827374924382 box36647_15_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254 box36647_15_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397 box36647_15_gram129_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a052405298428742 box36647_15_gram129_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382 box36647_15_gram129_run40_eq (box36647_15_gram129_run48_eq))))))

def box36647_15_gram129 : Tree 11 := .close 56 0x8230321082a980a9a098a0843274a96492547254315421548073749280924382437290724072a452a05240529842874290417021502132707120312082a95397a465426521653274a964956493549254725491547154615470838273749243824372a452984287425342425140513270
private theorem box36647_15_gram129_checked : box36647_15_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram129_run (by decide +kernel)

def box36647_15_gram127 : Tree 11 := .split 76 0x53977083827374924382874293423270708382734382874232707254708382737492874232707254708382738742327070838273749287423270725470838273749287423270725470838273749287423270725470838273749287423270725470837492874282a9986472547492804182a681a686a4a9649254725450614051502143a87495a465a2654265a16521659564615461526052 4 5 (47612569446528) box36647_15_gram128 box36647_15_gram129
private theorem box36647_15_gram127_checked : box36647_15_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram127_run box36647_15_gram127_left_eq box36647_15_gram127_right_eq box36647_15_gram128_checked box36647_15_gram129_checked

private def box36647_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram126_right.bind (run row36647Orientation.signs 8 0x804182a642a681a692547254a452405150217495a465a2654265a1652165956461546152a052))).map Grid.toRows)
private def box36647_15_gram130_run0 : Option (Grid 11) := box36647_15_gram130_run0Rows.map Grid.ofRows
private theorem box36647_15_gram130_run0_eq : (box36647_15_gram126_right.bind (run row36647Orientation.signs 8 0x804182a642a681a692547254a452405150217495a465a2654265a1652165956461546152a052)) = box36647_15_gram130_run0 := by decide +kernel

private def box36647_15_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram130_run0.bind (run row36647Orientation.signs 8 0x804182a642a681a692547254a452405150217495a465))).map Grid.toRows)
private def box36647_15_gram130_run8 : Option (Grid 11) := box36647_15_gram130_run8Rows.map Grid.ofRows
private theorem box36647_15_gram130_run8_eq : (box36647_15_gram130_run0.bind (run row36647Orientation.signs 8 0x804182a642a681a692547254a452405150217495a465)) = box36647_15_gram130_run8 := by decide +kernel

private def box36647_15_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram130_run8.bind (run row36647Orientation.signs 3 0x804182a642a6))).map Grid.toRows)
private def box36647_15_gram130_run16 : Option (Grid 11) := box36647_15_gram130_run16Rows.map Grid.ofRows
private theorem box36647_15_gram130_run16_eq : (box36647_15_gram130_run8.bind (run row36647Orientation.signs 3 0x804182a642a6)) = box36647_15_gram130_run16 := by decide +kernel

private theorem box36647_15_gram130_run : box36647_15_gram126_right.bind (run row36647Orientation.signs 19 0x804182a642a681a692547254a452405150217495a465a2654265a1652165956461546152a052) = box36647_15_gram130_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x804182a642a681a692547254a452405150217495a465a2654265a1652165956461546152a052 box36647_15_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x804182a642a681a692547254a452405150217495a465 box36647_15_gram130_run8_eq (box36647_15_gram130_run16_eq))

private def box36647_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram130_run16 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram130_left : Option (Grid 11) := box36647_15_gram130_leftRows.map Grid.ofRows
private theorem box36647_15_gram130_left_eq : splitChild? row36647Orientation.signs box36647_15_gram130_run16 0 0 4 5 (47612569446528) false = box36647_15_gram130_left := by decide +kernel

private def box36647_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram130_run16 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram130_right : Option (Grid 11) := box36647_15_gram130_rightRows.map Grid.ofRows
private theorem box36647_15_gram130_right_eq : splitChild? row36647Orientation.signs box36647_15_gram130_run16 0 0 4 5 (47612569446528) true = box36647_15_gram130_right := by decide +kernel

private def box36647_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram130_left.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a49564725461547083a452874242514051))).map Grid.toRows)
private def box36647_15_gram131_run0 : Option (Grid 11) := box36647_15_gram131_run0Rows.map Grid.ofRows
private theorem box36647_15_gram131_run0_eq : (box36647_15_gram130_left.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a49564725461547083a452874242514051)) = box36647_15_gram131_run0 := by decide +kernel

private def box36647_15_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram131_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a4))).map Grid.toRows)
private def box36647_15_gram131_run8 : Option (Grid 11) := box36647_15_gram131_run8Rows.map Grid.ofRows
private theorem box36647_15_gram131_run8_eq : (box36647_15_gram131_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a4)) = box36647_15_gram131_run8 := by decide +kernel

private def box36647_15_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram131_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a96498649254725471542154708382738742))).map Grid.toRows)
private def box36647_15_gram131_run16 : Option (Grid 11) := box36647_15_gram131_run16Rows.map Grid.ofRows
private theorem box36647_15_gram131_run16_eq : (box36647_15_gram131_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a96498649254725471542154708382738742)) = box36647_15_gram131_run16 := by decide +kernel

private def box36647_15_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram131_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964))).map Grid.toRows)
private def box36647_15_gram131_run24 : Option (Grid 11) := box36647_15_gram131_run24Rows.map Grid.ofRows
private theorem box36647_15_gram131_run24_eq : (box36647_15_gram131_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928072874274517021712082a9a964)) = box36647_15_gram131_run24 := by decide +kernel

private def box36647_15_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram131_run24.bind (run row36647Orientation.signs 4 0x7210715470838073))).map Grid.toRows)
private def box36647_15_gram131_run32 : Option (Grid 11) := box36647_15_gram131_run32Rows.map Grid.ofRows
private theorem box36647_15_gram131_run32_eq : (box36647_15_gram131_run24.bind (run row36647Orientation.signs 4 0x7210715470838073)) = box36647_15_gram131_run32 := by decide +kernel

private theorem box36647_15_gram131_run : box36647_15_gram130_left.bind (run row36647Orientation.signs 36 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a49564725461547083a452874242514051) = box36647_15_gram131_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a49564725461547083a452874242514051 box36647_15_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a4 box36647_15_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x721071547083807374928072874274517021712082a9a96498649254725471542154708382738742 box36647_15_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x721071547083807374928072874274517021712082a9a964 box36647_15_gram131_run24_eq (box36647_15_gram131_run32_eq))))

def box36647_15_gram131 : Tree 11 := .close 36 0x721071547083807374928072874274517021712082a9a964986492547254715421547083827387428041327082a681a674954265a16586a49564725461547083a452874242514051
private theorem box36647_15_gram131_checked : box36647_15_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram131_run (by decide +kernel)

private def box36647_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram130_right.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a495647254615470837492a45287424251))).map Grid.toRows)
private def box36647_15_gram132_run0 : Option (Grid 11) := box36647_15_gram132_run0Rows.map Grid.ofRows
private theorem box36647_15_gram132_run0_eq : (box36647_15_gram130_right.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a495647254615470837492a45287424251)) = box36647_15_gram132_run0 := by decide +kernel

private def box36647_15_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run0.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a4))).map Grid.toRows)
private def box36647_15_gram132_run8 : Option (Grid 11) := box36647_15_gram132_run8Rows.map Grid.ofRows
private theorem box36647_15_gram132_run8_eq : (box36647_15_gram132_run0.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a4)) = box36647_15_gram132_run8 := by decide +kernel

private def box36647_15_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run8.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021))).map Grid.toRows)
private def box36647_15_gram132_run16 : Option (Grid 11) := box36647_15_gram132_run16Rows.map Grid.ofRows
private theorem box36647_15_gram132_run16_eq : (box36647_15_gram132_run8.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021)) = box36647_15_gram132_run16 := by decide +kernel

private def box36647_15_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run16.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a964986492547254915471542154))).map Grid.toRows)
private def box36647_15_gram132_run24 : Option (Grid 11) := box36647_15_gram132_run24Rows.map Grid.ofRows
private theorem box36647_15_gram132_run24_eq : (box36647_15_gram132_run16.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a964986492547254915471542154)) = box36647_15_gram132_run24 := by decide +kernel

private def box36647_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run24.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a6))).map Grid.toRows)
private def box36647_15_gram132_run32 : Option (Grid 11) := box36647_15_gram132_run32Rows.map Grid.ofRows
private theorem box36647_15_gram132_run32_eq : (box36647_15_gram132_run24.bind (run row36647Orientation.signs 8 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a6)) = box36647_15_gram132_run32 := by decide +kernel

private def box36647_15_gram132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run32.bind (run row36647Orientation.signs 8 0xa098a0759075a76576949574507498647654708380737492907280728742))).map Grid.toRows)
private def box36647_15_gram132_run40 : Option (Grid 11) := box36647_15_gram132_run40Rows.map Grid.ofRows
private theorem box36647_15_gram132_run40_eq : (box36647_15_gram132_run32.bind (run row36647Orientation.signs 8 0xa098a0759075a76576949574507498647654708380737492907280728742)) = box36647_15_gram132_run40 := by decide +kernel

private def box36647_15_gram132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram132_run40.bind (run row36647Orientation.signs 7 0xa098a0759075a765769495745074))).map Grid.toRows)
private def box36647_15_gram132_run48 : Option (Grid 11) := box36647_15_gram132_run48Rows.map Grid.ofRows
private theorem box36647_15_gram132_run48_eq : (box36647_15_gram132_run40.bind (run row36647Orientation.signs 7 0xa098a0759075a765769495745074)) = box36647_15_gram132_run48 := by decide +kernel

private theorem box36647_15_gram132_run : box36647_15_gram130_right.bind (run row36647Orientation.signs 55 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a495647254615470837492a45287424251) = box36647_15_gram132_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a495647254615470837492a45287424251 box36647_15_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 39 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a4 box36647_15_gram132_run8_eq (run_from_eq row36647Orientation.signs 8 31 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021 box36647_15_gram132_run16_eq (run_from_eq row36647Orientation.signs 8 23 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a964986492547254915471542154 box36647_15_gram132_run24_eq (run_from_eq row36647Orientation.signs 8 15 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a6 box36647_15_gram132_run32_eq (run_from_eq row36647Orientation.signs 8 7 0xa098a0759075a76576949574507498647654708380737492907280728742 box36647_15_gram132_run40_eq (box36647_15_gram132_run48_eq))))))

def box36647_15_gram132 : Tree 11 := .close 55 0xa098a0759075a7657694957450749864765470838073749290728072874274519041a02170215021712082a942a686a4a96498649254725491547154215470838273a452a7428742405180415021327082a642a681a621a67495a16586a495647254615470837492a45287424251
private theorem box36647_15_gram132_checked : box36647_15_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram132_run (by decide +kernel)

def box36647_15_gram130 : Tree 11 := .split 19 0x804182a642a681a692547254a452405150217495a465a2654265a1652165956461546152a052 4 5 (47612569446528) box36647_15_gram131 box36647_15_gram132
private theorem box36647_15_gram130_checked : box36647_15_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram130_run box36647_15_gram130_left_eq box36647_15_gram130_right_eq box36647_15_gram131_checked box36647_15_gram132_checked

def box36647_15_gram126 : Tree 11 := .split 3 0x502121656154 5 6 (90587810997658) box36647_15_gram127 box36647_15_gram130
private theorem box36647_15_gram126_checked : box36647_15_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram116_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram126_run box36647_15_gram126_left_eq box36647_15_gram126_right_eq box36647_15_gram127_checked box36647_15_gram130_checked

def box36647_15_gram116 : Tree 11 := .split 1 0x4251 4 6 (-188816934543098) box36647_15_gram117 box36647_15_gram126
theorem box36647_15_gram116_checked : box36647_15_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram116_run box36647_15_gram116_left_eq box36647_15_gram116_right_eq box36647_15_gram117_checked box36647_15_gram126_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
