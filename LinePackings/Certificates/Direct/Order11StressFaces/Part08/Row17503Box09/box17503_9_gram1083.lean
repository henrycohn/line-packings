module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1082_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram1083_run0 : Option (Grid 11) := box17503_9_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1083_run0_eq : (box17503_9_gram1082_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram1083_run0 := by decide +kernel

private theorem box17503_9_gram1083_run : box17503_9_gram1082_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram1083_run0 :=
  box17503_9_gram1083_run0_eq

private def box17503_9_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1083_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram1083_left : Option (Grid 11) := box17503_9_gram1083_leftRows.map Grid.ofRows
private theorem box17503_9_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1083_run0 0 0 1 10 (110497207829156) false = box17503_9_gram1083_left := by decide +kernel

private def box17503_9_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1083_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram1083_right : Option (Grid 11) := box17503_9_gram1083_rightRows.map Grid.ofRows
private theorem box17503_9_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1083_run0 0 0 1 10 (110497207829156) true = box17503_9_gram1083_right := by decide +kernel

private def box17503_9_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1083_left.bind (run row17503Orientation.signs 3 0xa083a381a371))).map Grid.toRows)
private def box17503_9_gram1084_run0 : Option (Grid 11) := box17503_9_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1084_run0_eq : (box17503_9_gram1083_left.bind (run row17503Orientation.signs 3 0xa083a381a371)) = box17503_9_gram1084_run0 := by decide +kernel

private theorem box17503_9_gram1084_run : box17503_9_gram1083_left.bind (run row17503Orientation.signs 3 0xa083a381a371) = box17503_9_gram1084_run0 :=
  box17503_9_gram1084_run0_eq

private def box17503_9_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1084_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1084_left : Option (Grid 11) := box17503_9_gram1084_leftRows.map Grid.ofRows
private theorem box17503_9_gram1084_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1084_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1084_left := by decide +kernel

private def box17503_9_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1084_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1084_right : Option (Grid 11) := box17503_9_gram1084_rightRows.map Grid.ofRows
private theorem box17503_9_gram1084_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1084_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1084_right := by decide +kernel

private def box17503_9_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1084_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a582a575a1a25151a8a081))).map Grid.toRows)
private def box17503_9_gram1085_run0 : Option (Grid 11) := box17503_9_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1085_run0_eq : (box17503_9_gram1084_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a582a575a1a25151a8a081)) = box17503_9_gram1085_run0 := by decide +kernel

private def box17503_9_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1085_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1085_run8 : Option (Grid 11) := box17503_9_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1085_run8_eq : (box17503_9_gram1085_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_9_gram1085_run8 := by decide +kernel

private def box17503_9_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1085_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_9_gram1085_run16 : Option (Grid 11) := box17503_9_gram1085_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1085_run16_eq : (box17503_9_gram1085_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_9_gram1085_run16 := by decide +kernel

private theorem box17503_9_gram1085_run : box17503_9_gram1084_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a582a575a1a25151a8a081) = box17503_9_gram1085_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a582a575a1a25151a8a081 box17503_9_gram1085_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_9_gram1085_run8_eq (box17503_9_gram1085_run16_eq))

private def box17503_9_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1085_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1085_left : Option (Grid 11) := box17503_9_gram1085_leftRows.map Grid.ofRows
private theorem box17503_9_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1085_run16 0 0 1 8 (161932018082701) false = box17503_9_gram1085_left := by decide +kernel

private def box17503_9_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1085_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1085_right : Option (Grid 11) := box17503_9_gram1085_rightRows.map Grid.ofRows
private theorem box17503_9_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1085_run16 0 0 1 8 (161932018082701) true = box17503_9_gram1085_right := by decide +kernel

private def box17503_9_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1085_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781725121a0918487a184a1a081))).map Grid.toRows)
private def box17503_9_gram1086_run0 : Option (Grid 11) := box17503_9_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1086_run0_eq : (box17503_9_gram1085_left.bind (run row17503Orientation.signs 8 0x927697a192a1a9819781725121a0918487a184a1a081)) = box17503_9_gram1086_run0 := by decide +kernel

private def box17503_9_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1086_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_9_gram1086_run8 : Option (Grid 11) := box17503_9_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1086_run8_eq : (box17503_9_gram1086_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_9_gram1086_run8 := by decide +kernel

private theorem box17503_9_gram1086_run : box17503_9_gram1085_left.bind (run row17503Orientation.signs 11 0x927697a192a1a9819781725121a0918487a184a1a081) = box17503_9_gram1086_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a9819781725121a0918487a184a1a081 box17503_9_gram1086_run0_eq (box17503_9_gram1086_run8_eq)

def box17503_9_gram1086 : Tree 11 := .close 11 0x927697a192a1a9819781725121a0918487a184a1a081
private theorem box17503_9_gram1086_checked : box17503_9_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1085_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1086_run (by decide +kernel)

private def box17503_9_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1085_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a851a850a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_9_gram1087_run0 : Option (Grid 11) := box17503_9_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1087_run0_eq : (box17503_9_gram1085_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a851a850a890a4918484a140a1a0818031)) = box17503_9_gram1087_run0 := by decide +kernel

private def box17503_9_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1087_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a8))).map Grid.toRows)
private def box17503_9_gram1087_run8 : Option (Grid 11) := box17503_9_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1087_run8_eq : (box17503_9_gram1087_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a8)) = box17503_9_gram1087_run8 := by decide +kernel

private def box17503_9_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1087_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1))).map Grid.toRows)
private def box17503_9_gram1087_run16 : Option (Grid 11) := box17503_9_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1087_run16_eq : (box17503_9_gram1087_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9809276a2859084954354a190a1)) = box17503_9_gram1087_run16 := by decide +kernel

private def box17503_9_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1087_run16.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_9_gram1087_run24 : Option (Grid 11) := box17503_9_gram1087_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1087_run24_eq : (box17503_9_gram1087_run16.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_9_gram1087_run24 := by decide +kernel

private theorem box17503_9_gram1087_run : box17503_9_gram1085_right.bind (run row17503Orientation.signs 27 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a851a850a890a4918484a140a1a0818031) = box17503_9_gram1087_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a851a850a890a4918484a140a1a0818031 box17503_9_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a8 box17503_9_gram1087_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a1a9809276a2859084954354a190a1 box17503_9_gram1087_run16_eq (box17503_9_gram1087_run24_eq)))

def box17503_9_gram1087 : Tree 11 := .close 27 0x809490a2905292a1a9809276a2859084954354a190a1a981938143814081725182a021a091a851a850a890a4918484a140a1a0818031
private theorem box17503_9_gram1087_checked : box17503_9_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1085_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1087_run (by decide +kernel)

def box17503_9_gram1085 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a087a582a575a1a25151a8a081 1 8 (161932018082701) box17503_9_gram1086 box17503_9_gram1087
private theorem box17503_9_gram1085_checked : box17503_9_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1084_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1085_run box17503_9_gram1085_left_eq box17503_9_gram1085_right_eq box17503_9_gram1086_checked box17503_9_gram1087_checked

private def box17503_9_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1084_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1088_run0 : Option (Grid 11) := box17503_9_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1088_run0_eq : (box17503_9_gram1084_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a19381a25151a8918487a384a1a381a081)) = box17503_9_gram1088_run0 := by decide +kernel

private def box17503_9_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1088_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a1))).map Grid.toRows)
private def box17503_9_gram1088_run8 : Option (Grid 11) := box17503_9_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1088_run8_eq : (box17503_9_gram1088_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a1)) = box17503_9_gram1088_run8 := by decide +kernel

private def box17503_9_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1088_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1))).map Grid.toRows)
private def box17503_9_gram1088_run16 : Option (Grid 11) := box17503_9_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1088_run16_eq : (box17503_9_gram1088_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28574a1)) = box17503_9_gram1088_run16 := by decide +kernel

private theorem box17503_9_gram1088_run : box17503_9_gram1084_right.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a19381a25151a8918487a384a1a381a081) = box17503_9_gram1088_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a19381a25151a8918487a384a1a381a081 box17503_9_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a1 box17503_9_gram1088_run8_eq (box17503_9_gram1088_run16_eq))

private def box17503_9_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1088_run16 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1088_left : Option (Grid 11) := box17503_9_gram1088_leftRows.map Grid.ofRows
private theorem box17503_9_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1088_run16 0 0 1 8 (161932018082701) false = box17503_9_gram1088_left := by decide +kernel

private def box17503_9_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1088_run16 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1088_right : Option (Grid 11) := box17503_9_gram1088_rightRows.map Grid.ofRows
private theorem box17503_9_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1088_run16 0 0 1 8 (161932018082701) true = box17503_9_gram1088_right := by decide +kernel

private def box17503_9_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1088_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a172a1a9819781a0814081803182a021a0))).map Grid.toRows)
private def box17503_9_gram1089_run0 : Option (Grid 11) := box17503_9_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1089_run0_eq : (box17503_9_gram1088_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a172a1a9819781a0814081803182a021a0)) = box17503_9_gram1089_run0 := by decide +kernel

private def box17503_9_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1089_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a1))).map Grid.toRows)
private def box17503_9_gram1089_run8 : Option (Grid 11) := box17503_9_gram1089_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1089_run8_eq : (box17503_9_gram1089_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a1)) = box17503_9_gram1089_run8 := by decide +kernel

private def box17503_9_gram1089_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1089_run8.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a981a92142a0))).map Grid.toRows)
private def box17503_9_gram1089_run16 : Option (Grid 11) := box17503_9_gram1089_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1089_run16_eq : (box17503_9_gram1089_run8.bind (run row17503Orientation.signs 7 0xa94292a142a1a291a981a92142a0)) = box17503_9_gram1089_run16 := by decide +kernel

private theorem box17503_9_gram1089_run : box17503_9_gram1088_left.bind (run row17503Orientation.signs 23 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a172a1a9819781a0814081803182a021a0) = box17503_9_gram1089_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a172a1a9819781a0814081803182a021a0 box17503_9_gram1089_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a1 box17503_9_gram1089_run8_eq (box17503_9_gram1089_run16_eq))

def box17503_9_gram1089 : Tree 11 := .close 23 0xa94292a142a1a291a981a92142a021a021a942989276a285918484a192a172a1a9819781a0814081803182a021a0
private theorem box17503_9_gram1089_checked : box17503_9_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1088_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1089_run (by decide +kernel)

private def box17503_9_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1088_right.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a89184918384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_9_gram1090_run0 : Option (Grid 11) := box17503_9_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1090_run0_eq : (box17503_9_gram1088_right.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a89184918384a1a3819381a08140818031)) = box17503_9_gram1090_run0 := by decide +kernel

private def box17503_9_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1090_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a8))).map Grid.toRows)
private def box17503_9_gram1090_run8 : Option (Grid 11) := box17503_9_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1090_run8_eq : (box17503_9_gram1090_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a8)) = box17503_9_gram1090_run8 := by decide +kernel

private def box17503_9_gram1090_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1090_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a9819781))).map Grid.toRows)
private def box17503_9_gram1090_run16 : Option (Grid 11) := box17503_9_gram1090_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1090_run16_eq : (box17503_9_gram1090_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a28592859543976254a192a1a9819781)) = box17503_9_gram1090_run16 := by decide +kernel

private def box17503_9_gram1090_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1090_run16.bind (run row17503Orientation.signs 4 0x429842a772969276))).map Grid.toRows)
private def box17503_9_gram1090_run24 : Option (Grid 11) := box17503_9_gram1090_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1090_run24_eq : (box17503_9_gram1090_run16.bind (run row17503Orientation.signs 4 0x429842a772969276)) = box17503_9_gram1090_run24 := by decide +kernel

private theorem box17503_9_gram1090_run : box17503_9_gram1088_right.bind (run row17503Orientation.signs 28 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a89184918384a1a3819381a08140818031) = box17503_9_gram1090_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a89184918384a1a3819381a08140818031 box17503_9_gram1090_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a8 box17503_9_gram1090_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429842a772969276a28592859543976254a192a1a9819781 box17503_9_gram1090_run16_eq (box17503_9_gram1090_run24_eq)))

def box17503_9_gram1090 : Tree 11 := .close 28 0x429842a772969276a28592859543976254a192a1a981978193814381725182a042a021a053a851a89184918384a1a3819381a08140818031
private theorem box17503_9_gram1090_checked : box17503_9_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1088_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1090_run (by decide +kernel)

def box17503_9_gram1088 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28574a1745182a0a0879183708387a175a154a19381a25151a8918487a384a1a381a081 1 8 (161932018082701) box17503_9_gram1089 box17503_9_gram1090
private theorem box17503_9_gram1088_checked : box17503_9_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1084_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1088_run box17503_9_gram1088_left_eq box17503_9_gram1088_right_eq box17503_9_gram1089_checked box17503_9_gram1090_checked

def box17503_9_gram1084 : Tree 11 := .split 3 0xa083a381a371 8 10 (-85348871611687) box17503_9_gram1085 box17503_9_gram1088
private theorem box17503_9_gram1084_checked : box17503_9_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1083_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1084_run box17503_9_gram1084_left_eq box17503_9_gram1084_right_eq box17503_9_gram1085_checked box17503_9_gram1088_checked

private def box17503_9_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1083_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram1091_run0 : Option (Grid 11) := box17503_9_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1091_run0_eq : (box17503_9_gram1083_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram1091_run0 := by decide +kernel

private theorem box17503_9_gram1091_run : box17503_9_gram1083_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram1091_run0 :=
  box17503_9_gram1091_run0_eq

private def box17503_9_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1091_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1091_left : Option (Grid 11) := box17503_9_gram1091_leftRows.map Grid.ofRows
private theorem box17503_9_gram1091_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1091_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1091_left := by decide +kernel

private def box17503_9_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1091_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1091_right : Option (Grid 11) := box17503_9_gram1091_rightRows.map Grid.ofRows
private theorem box17503_9_gram1091_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1091_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1091_right := by decide +kernel

private def box17503_9_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1091_left.bind (run row17503Orientation.signs 8 0x7451903175a154a19381a25175a891a851a882a5))).map Grid.toRows)
private def box17503_9_gram1092_run0 : Option (Grid 11) := box17503_9_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1092_run0_eq : (box17503_9_gram1091_left.bind (run row17503Orientation.signs 8 0x7451903175a154a19381a25175a891a851a882a5)) = box17503_9_gram1092_run0 := by decide +kernel

private def box17503_9_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1092_run0.bind (run row17503Orientation.signs 2 0x74519031))).map Grid.toRows)
private def box17503_9_gram1092_run8 : Option (Grid 11) := box17503_9_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1092_run8_eq : (box17503_9_gram1092_run0.bind (run row17503Orientation.signs 2 0x74519031)) = box17503_9_gram1092_run8 := by decide +kernel

private theorem box17503_9_gram1092_run : box17503_9_gram1091_left.bind (run row17503Orientation.signs 10 0x7451903175a154a19381a25175a891a851a882a5) = box17503_9_gram1092_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x7451903175a154a19381a25175a891a851a882a5 box17503_9_gram1092_run0_eq (box17503_9_gram1092_run8_eq)

private def box17503_9_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1092_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1092_left : Option (Grid 11) := box17503_9_gram1092_leftRows.map Grid.ofRows
private theorem box17503_9_gram1092_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1092_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1092_left := by decide +kernel

private def box17503_9_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1092_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1092_right : Option (Grid 11) := box17503_9_gram1092_rightRows.map Grid.ofRows
private theorem box17503_9_gram1092_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1092_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1092_right := by decide +kernel

private def box17503_9_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1092_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1093_run0 : Option (Grid 11) := box17503_9_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1093_run0_eq : (box17503_9_gram1092_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_9_gram1093_run0 := by decide +kernel

private def box17503_9_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1093_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_9_gram1093_run8 : Option (Grid 11) := box17503_9_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1093_run8_eq : (box17503_9_gram1093_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a0)) = box17503_9_gram1093_run8 := by decide +kernel

private def box17503_9_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1093_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a943))).map Grid.toRows)
private def box17503_9_gram1093_run16 : Option (Grid 11) := box17503_9_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1093_run16_eq : (box17503_9_gram1093_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a943)) = box17503_9_gram1093_run16 := by decide +kernel

private def box17503_9_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1093_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1))).map Grid.toRows)
private def box17503_9_gram1093_run24 : Option (Grid 11) := box17503_9_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1093_run24_eq : (box17503_9_gram1093_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1)) = box17503_9_gram1093_run24 := by decide +kernel

private def box17503_9_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1093_run24.bind (run row17503Orientation.signs 7 0x976297a192a172a1a94121a09180))).map Grid.toRows)
private def box17503_9_gram1093_run32 : Option (Grid 11) := box17503_9_gram1093_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1093_run32_eq : (box17503_9_gram1093_run24.bind (run row17503Orientation.signs 7 0x976297a192a172a1a94121a09180)) = box17503_9_gram1093_run32 := by decide +kernel

private theorem box17503_9_gram1093_run : box17503_9_gram1092_left.bind (run row17503Orientation.signs 39 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_9_gram1093_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_9_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a0 box17503_9_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a943 box17503_9_gram1093_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1 box17503_9_gram1093_run24_eq (box17503_9_gram1093_run32_eq))))

def box17503_9_gram1093 : Tree 11 := .close 39 0x976297a192a172a1a94121a09180a9207296a285928591a29762905292a1725182a021a07296a28592859084a9439543904354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1093_checked : box17503_9_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1092_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1093_run (by decide +kernel)

private def box17503_9_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1092_right.bind (run row17503Orientation.signs 8 0x4251a28582a0a285a94375a193814381a94182a091a851a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1094_run0 : Option (Grid 11) := box17503_9_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1094_run0_eq : (box17503_9_gram1092_right.bind (run row17503Orientation.signs 8 0x4251a28582a0a285a94375a193814381a94182a091a851a887a384a1a381a0818031)) = box17503_9_gram1094_run0 := by decide +kernel

private def box17503_9_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1094_run0.bind (run row17503Orientation.signs 8 0x4251a28582a0a285a94375a193814381a941))).map Grid.toRows)
private def box17503_9_gram1094_run8 : Option (Grid 11) := box17503_9_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1094_run8_eq : (box17503_9_gram1094_run0.bind (run row17503Orientation.signs 8 0x4251a28582a0a285a94375a193814381a941)) = box17503_9_gram1094_run8 := by decide +kernel

private def box17503_9_gram1094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1094_run8.bind (run row17503Orientation.signs 1 0x4251))).map Grid.toRows)
private def box17503_9_gram1094_run16 : Option (Grid 11) := box17503_9_gram1094_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1094_run16_eq : (box17503_9_gram1094_run8.bind (run row17503Orientation.signs 1 0x4251)) = box17503_9_gram1094_run16 := by decide +kernel

private theorem box17503_9_gram1094_run : box17503_9_gram1092_right.bind (run row17503Orientation.signs 17 0x4251a28582a0a285a94375a193814381a94182a091a851a887a384a1a381a0818031) = box17503_9_gram1094_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x4251a28582a0a285a94375a193814381a94182a091a851a887a384a1a381a0818031 box17503_9_gram1094_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x4251a28582a0a285a94375a193814381a941 box17503_9_gram1094_run8_eq (box17503_9_gram1094_run16_eq))

private def box17503_9_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1094_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1094_left : Option (Grid 11) := box17503_9_gram1094_leftRows.map Grid.ofRows
private theorem box17503_9_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1094_run16 0 0 1 10 (116784291883524) false = box17503_9_gram1094_left := by decide +kernel

private def box17503_9_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1094_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1094_right : Option (Grid 11) := box17503_9_gram1094_rightRows.map Grid.ofRows
private theorem box17503_9_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1094_run16 0 0 1 10 (116784291883524) true = box17503_9_gram1094_right := by decide +kernel

private def box17503_9_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1094_left.bind (run row17503Orientation.signs 8 0x905292a1502121a021a951a850a8927691849084954391a297a184a154a140a1a081725121a0))).map Grid.toRows)
private def box17503_9_gram1095_run0 : Option (Grid 11) := box17503_9_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1095_run0_eq : (box17503_9_gram1094_left.bind (run row17503Orientation.signs 8 0x905292a1502121a021a951a850a8927691849084954391a297a184a154a140a1a081725121a0)) = box17503_9_gram1095_run0 := by decide +kernel

private def box17503_9_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1095_run0.bind (run row17503Orientation.signs 8 0x905292a1502121a021a951a850a89276918490849543))).map Grid.toRows)
private def box17503_9_gram1095_run8 : Option (Grid 11) := box17503_9_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1095_run8_eq : (box17503_9_gram1095_run0.bind (run row17503Orientation.signs 8 0x905292a1502121a021a951a850a89276918490849543)) = box17503_9_gram1095_run8 := by decide +kernel

private def box17503_9_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1095_run8.bind (run row17503Orientation.signs 3 0x905292a15021))).map Grid.toRows)
private def box17503_9_gram1095_run16 : Option (Grid 11) := box17503_9_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1095_run16_eq : (box17503_9_gram1095_run8.bind (run row17503Orientation.signs 3 0x905292a15021)) = box17503_9_gram1095_run16 := by decide +kernel

private theorem box17503_9_gram1095_run : box17503_9_gram1094_left.bind (run row17503Orientation.signs 19 0x905292a1502121a021a951a850a8927691849084954391a297a184a154a140a1a081725121a0) = box17503_9_gram1095_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x905292a1502121a021a951a850a8927691849084954391a297a184a154a140a1a081725121a0 box17503_9_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1502121a021a951a850a89276918490849543 box17503_9_gram1095_run8_eq (box17503_9_gram1095_run16_eq))

def box17503_9_gram1095 : Tree 11 := .close 19 0x905292a1502121a021a951a850a8927691849084954391a297a184a154a140a1a081725121a0
private theorem box17503_9_gram1095_checked : box17503_9_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1094_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1095_run (by decide +kernel)

private def box17503_9_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1094_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276976297a192a1725121a091a89184a94387a184a174a1a381a081))).map Grid.toRows)
private def box17503_9_gram1096_run0 : Option (Grid 11) := box17503_9_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1096_run0_eq : (box17503_9_gram1094_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276976297a192a1725121a091a89184a94387a184a174a1a381a081)) = box17503_9_gram1096_run0 := by decide +kernel

private def box17503_9_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1096_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276976297a192a1725121a0))).map Grid.toRows)
private def box17503_9_gram1096_run8 : Option (Grid 11) := box17503_9_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1096_run8_eq : (box17503_9_gram1096_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276976297a192a1725121a0)) = box17503_9_gram1096_run8 := by decide +kernel

private def box17503_9_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1096_run8.bind (run row17503Orientation.signs 2 0x429882a7))).map Grid.toRows)
private def box17503_9_gram1096_run16 : Option (Grid 11) := box17503_9_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1096_run16_eq : (box17503_9_gram1096_run8.bind (run row17503Orientation.signs 2 0x429882a7)) = box17503_9_gram1096_run16 := by decide +kernel

private theorem box17503_9_gram1096_run : box17503_9_gram1094_right.bind (run row17503Orientation.signs 18 0x429882a742a772969276976297a192a1725121a091a89184a94387a184a174a1a381a081) = box17503_9_gram1096_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x429882a742a772969276976297a192a1725121a091a89184a94387a184a174a1a381a081 box17503_9_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x429882a742a772969276976297a192a1725121a0 box17503_9_gram1096_run8_eq (box17503_9_gram1096_run16_eq))

def box17503_9_gram1096 : Tree 11 := .close 18 0x429882a742a772969276976297a192a1725121a091a89184a94387a184a174a1a381a081
private theorem box17503_9_gram1096_checked : box17503_9_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1096_run (by decide +kernel)

def box17503_9_gram1094 : Tree 11 := .split 17 0x4251a28582a0a285a94375a193814381a94182a091a851a887a384a1a381a0818031 1 10 (116784291883524) box17503_9_gram1095 box17503_9_gram1096
private theorem box17503_9_gram1094_checked : box17503_9_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1092_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1094_run box17503_9_gram1094_left_eq box17503_9_gram1094_right_eq box17503_9_gram1095_checked box17503_9_gram1096_checked

def box17503_9_gram1092 : Tree 11 := .split 10 0x7451903175a154a19381a25175a891a851a882a5 1 8 (161932018082701) box17503_9_gram1093 box17503_9_gram1094
private theorem box17503_9_gram1092_checked : box17503_9_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1091_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1092_run box17503_9_gram1092_left_eq box17503_9_gram1092_right_eq box17503_9_gram1093_checked box17503_9_gram1094_checked

private def box17503_9_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1091_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_9_gram1097_run0 : Option (Grid 11) := box17503_9_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1097_run0_eq : (box17503_9_gram1091_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_9_gram1097_run0 := by decide +kernel

private theorem box17503_9_gram1097_run : box17503_9_gram1091_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_9_gram1097_run0 :=
  box17503_9_gram1097_run0_eq

private def box17503_9_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1097_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1097_left : Option (Grid 11) := box17503_9_gram1097_leftRows.map Grid.ofRows
private theorem box17503_9_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1097_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1097_left := by decide +kernel

private def box17503_9_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1097_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1097_right : Option (Grid 11) := box17503_9_gram1097_rightRows.map Grid.ofRows
private theorem box17503_9_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1097_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1097_right := by decide +kernel

private def box17503_9_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1097_left.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1098_run0 : Option (Grid 11) := box17503_9_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1098_run0_eq : (box17503_9_gram1097_left.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031)) = box17503_9_gram1098_run0 := by decide +kernel

private def box17503_9_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1098_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a8))).map Grid.toRows)
private def box17503_9_gram1098_run8 : Option (Grid 11) := box17503_9_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1098_run8_eq : (box17503_9_gram1098_run0.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a8)) = box17503_9_gram1098_run8 := by decide +kernel

private def box17503_9_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1098_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a285908491839543))).map Grid.toRows)
private def box17503_9_gram1098_run16 : Option (Grid 11) := box17503_9_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1098_run16_eq : (box17503_9_gram1098_run8.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a285908491839543)) = box17503_9_gram1098_run16 := by decide +kernel

private def box17503_9_gram1098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1098_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a1))).map Grid.toRows)
private def box17503_9_gram1098_run24 : Option (Grid 11) := box17503_9_gram1098_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1098_run24_eq : (box17503_9_gram1098_run16.bind (run row17503Orientation.signs 8 0xa9219180a9402140a92042984098a285928591a2905292a1)) = box17503_9_gram1098_run24 := by decide +kernel

private def box17503_9_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1098_run24.bind (run row17503Orientation.signs 4 0xa9219180a9402140))).map Grid.toRows)
private def box17503_9_gram1098_run32 : Option (Grid 11) := box17503_9_gram1098_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1098_run32_eq : (box17503_9_gram1098_run24.bind (run row17503Orientation.signs 4 0xa9219180a9402140)) = box17503_9_gram1098_run32 := by decide +kernel

private theorem box17503_9_gram1098_run : box17503_9_gram1097_left.bind (run row17503Orientation.signs 36 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031) = box17503_9_gram1098_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031 box17503_9_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a8 box17503_9_gram1098_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a285908491839543 box17503_9_gram1098_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa9219180a9402140a92042984098a285928591a2905292a1 box17503_9_gram1098_run24_eq (box17503_9_gram1098_run32_eq))))

def box17503_9_gram1098 : Tree 11 := .close 36 0xa9219180a9402140a92042984098a285928591a2905292a142a182a042a021a0a28590849183954354a1a981938143814081903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_9_gram1098_checked : box17503_9_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1097_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1098_run (by decide +kernel)

private def box17503_9_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1097_right.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a850a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1099_run0 : Option (Grid 11) := box17503_9_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1099_run0_eq : (box17503_9_gram1097_right.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a850a890a4918484a140a1a381a0818031)) = box17503_9_gram1099_run0 := by decide +kernel

private def box17503_9_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1099_run0.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a8))).map Grid.toRows)
private def box17503_9_gram1099_run8 : Option (Grid 11) := box17503_9_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1099_run8_eq : (box17503_9_gram1099_run0.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a8)) = box17503_9_gram1099_run8 := by decide +kernel

private def box17503_9_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1099_run8.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a1))).map Grid.toRows)
private def box17503_9_gram1099_run16 : Option (Grid 11) := box17503_9_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1099_run16_eq : (box17503_9_gram1099_run8.bind (run row17503Orientation.signs 8 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a1)) = box17503_9_gram1099_run16 := by decide +kernel

private def box17503_9_gram1099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1099_run16.bind (run row17503Orientation.signs 7 0x908490a24081a0418490a980a940))).map Grid.toRows)
private def box17503_9_gram1099_run24 : Option (Grid 11) := box17503_9_gram1099_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1099_run24_eq : (box17503_9_gram1099_run16.bind (run row17503Orientation.signs 7 0x908490a24081a0418490a980a940)) = box17503_9_gram1099_run24 := by decide +kernel

private theorem box17503_9_gram1099_run : box17503_9_gram1097_right.bind (run row17503Orientation.signs 31 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a850a890a4918484a140a1a381a0818031) = box17503_9_gram1099_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a850a890a4918484a140a1a381a0818031 box17503_9_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a8 box17503_9_gram1099_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a1 box17503_9_gram1099_run16_eq (box17503_9_gram1099_run24_eq)))

def box17503_9_gram1099 : Tree 11 := .close 31 0x908490a24081a0418490a980a94040989052a285928582a0a285954354a190a1a9819381438182a053a891a851a850a890a4918484a140a1a381a0818031
private theorem box17503_9_gram1099_checked : box17503_9_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1097_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1099_run (by decide +kernel)

def box17503_9_gram1097 : Tree 11 := .split 2 0xa25151a8 1 8 (161932018082701) box17503_9_gram1098 box17503_9_gram1099
private theorem box17503_9_gram1097_checked : box17503_9_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1091_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1097_run box17503_9_gram1097_left_eq box17503_9_gram1097_right_eq box17503_9_gram1098_checked box17503_9_gram1099_checked

def box17503_9_gram1091 : Tree 11 := .split 2 0x91a451a4 8 10 (-85348871611687) box17503_9_gram1092 box17503_9_gram1097
private theorem box17503_9_gram1091_checked : box17503_9_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1083_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1091_run box17503_9_gram1091_left_eq box17503_9_gram1091_right_eq box17503_9_gram1092_checked box17503_9_gram1097_checked

def box17503_9_gram1083 : Tree 11 := .split 1 0x8031 1 10 (110497207829156) box17503_9_gram1084 box17503_9_gram1091
theorem box17503_9_gram1083_checked : box17503_9_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1083_run box17503_9_gram1083_left_eq box17503_9_gram1083_right_eq box17503_9_gram1084_checked box17503_9_gram1091_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
