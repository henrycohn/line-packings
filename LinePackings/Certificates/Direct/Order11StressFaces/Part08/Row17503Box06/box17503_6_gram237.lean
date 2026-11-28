module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram236_left.bind (run row17503Orientation.signs 3 0x75a882a5a285))).map Grid.toRows)
private def box17503_6_gram237_run0 : Option (Grid 11) := box17503_6_gram237_run0Rows.map Grid.ofRows
private theorem box17503_6_gram237_run0_eq : (box17503_6_gram236_left.bind (run row17503Orientation.signs 3 0x75a882a5a285)) = box17503_6_gram237_run0 := by decide +kernel

private theorem box17503_6_gram237_run : box17503_6_gram236_left.bind (run row17503Orientation.signs 3 0x75a882a5a285) = box17503_6_gram237_run0 :=
  box17503_6_gram237_run0_eq

private def box17503_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram237_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram237_left : Option (Grid 11) := box17503_6_gram237_leftRows.map Grid.ofRows
private theorem box17503_6_gram237_left_eq : splitChild? row17503Orientation.signs box17503_6_gram237_run0 0 0 1 8 (172583114980650) false = box17503_6_gram237_left := by decide +kernel

private def box17503_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram237_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram237_right : Option (Grid 11) := box17503_6_gram237_rightRows.map Grid.ofRows
private theorem box17503_6_gram237_right_eq : splitChild? row17503Orientation.signs box17503_6_gram237_run0 0 0 1 8 (172583114980650) true = box17503_6_gram237_right := by decide +kernel

private def box17503_6_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram237_left.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_6_gram238_run0 : Option (Grid 11) := box17503_6_gram238_run0Rows.map Grid.ofRows
private theorem box17503_6_gram238_run0_eq : (box17503_6_gram237_left.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_6_gram238_run0 := by decide +kernel

private theorem box17503_6_gram238_run : box17503_6_gram237_left.bind (run row17503Orientation.signs 1 0x51a8) = box17503_6_gram238_run0 :=
  box17503_6_gram238_run0_eq

private def box17503_6_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram238_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram238_left : Option (Grid 11) := box17503_6_gram238_leftRows.map Grid.ofRows
private theorem box17503_6_gram238_left_eq : splitChild? row17503Orientation.signs box17503_6_gram238_run0 0 0 1 10 (82749342637072) false = box17503_6_gram238_left := by decide +kernel

private def box17503_6_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram238_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram238_right : Option (Grid 11) := box17503_6_gram238_rightRows.map Grid.ofRows
private theorem box17503_6_gram238_right_eq : splitChild? row17503Orientation.signs box17503_6_gram238_run0 0 0 1 10 (82749342637072) true = box17503_6_gram238_right := by decide +kernel

private def box17503_6_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram238_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_6_gram239_run0 : Option (Grid 11) := box17503_6_gram239_run0Rows.map Grid.ofRows
private theorem box17503_6_gram239_run0_eq : (box17503_6_gram238_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_6_gram239_run0 := by decide +kernel

private theorem box17503_6_gram239_run : box17503_6_gram238_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_6_gram239_run0 :=
  box17503_6_gram239_run0_eq

private def box17503_6_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram239_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram239_left : Option (Grid 11) := box17503_6_gram239_leftRows.map Grid.ofRows
private theorem box17503_6_gram239_left_eq : splitChild? row17503Orientation.signs box17503_6_gram239_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram239_left := by decide +kernel

private def box17503_6_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram239_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram239_right : Option (Grid 11) := box17503_6_gram239_rightRows.map Grid.ofRows
private theorem box17503_6_gram239_right_eq : splitChild? row17503Orientation.signs box17503_6_gram239_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram239_right := by decide +kernel

private def box17503_6_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram239_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1))).map Grid.toRows)
private def box17503_6_gram240_run0 : Option (Grid 11) := box17503_6_gram240_run0Rows.map Grid.ofRows
private theorem box17503_6_gram240_run0_eq : (box17503_6_gram239_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1)) = box17503_6_gram240_run0 := by decide +kernel

private theorem box17503_6_gram240_run : box17503_6_gram239_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1) = box17503_6_gram240_run0 :=
  box17503_6_gram240_run0_eq

private def box17503_6_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram240_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram240_left : Option (Grid 11) := box17503_6_gram240_leftRows.map Grid.ofRows
private theorem box17503_6_gram240_left_eq : splitChild? row17503Orientation.signs box17503_6_gram240_run0 0 0 1 8 (160261277774816) false = box17503_6_gram240_left := by decide +kernel

private def box17503_6_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram240_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram240_right : Option (Grid 11) := box17503_6_gram240_rightRows.map Grid.ofRows
private theorem box17503_6_gram240_right_eq : splitChild? row17503Orientation.signs box17503_6_gram240_run0 0 0 1 8 (160261277774816) true = box17503_6_gram240_right := by decide +kernel

private def box17503_6_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram240_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a021a051a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram241_run0 : Option (Grid 11) := box17503_6_gram241_run0Rows.map Grid.ofRows
private theorem box17503_6_gram241_run0_eq : (box17503_6_gram240_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a021a051a85187918487a384a1a381a0818031)) = box17503_6_gram241_run0 := by decide +kernel

private def box17503_6_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram241_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a021a0))).map Grid.toRows)
private def box17503_6_gram241_run8 : Option (Grid 11) := box17503_6_gram241_run8Rows.map Grid.ofRows
private theorem box17503_6_gram241_run8_eq : (box17503_6_gram241_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a94182a021a0)) = box17503_6_gram241_run8 := by decide +kernel

private def box17503_6_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram241_run8.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_6_gram241_run16 : Option (Grid 11) := box17503_6_gram241_run16Rows.map Grid.ofRows
private theorem box17503_6_gram241_run16_eq : (box17503_6_gram241_run8.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_6_gram241_run16 := by decide +kernel

private theorem box17503_6_gram241_run : box17503_6_gram240_left.bind (run row17503Orientation.signs 17 0x21a77296a28597a192a1a251a94182a021a051a85187918487a384a1a381a0818031) = box17503_6_gram241_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x21a77296a28597a192a1a251a94182a021a051a85187918487a384a1a381a0818031 box17503_6_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28597a192a1a251a94182a021a0 box17503_6_gram241_run8_eq (box17503_6_gram241_run16_eq))

def box17503_6_gram241 : Tree 11 := .close 17 0x21a77296a28597a192a1a251a94182a021a051a85187918487a384a1a381a0818031
private theorem box17503_6_gram241_checked : box17503_6_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram240_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram241_run (by decide +kernel)

private def box17503_6_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram240_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram242_run0 : Option (Grid 11) := box17503_6_gram242_run0Rows.map Grid.ofRows
private theorem box17503_6_gram242_run0_eq : (box17503_6_gram240_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031)) = box17503_6_gram242_run0 := by decide +kernel

private def box17503_6_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram242_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285))).map Grid.toRows)
private def box17503_6_gram242_run8 : Option (Grid 11) := box17503_6_gram242_run8Rows.map Grid.ofRows
private theorem box17503_6_gram242_run8_eq : (box17503_6_gram242_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a051a8a285)) = box17503_6_gram242_run8 := by decide +kernel

private theorem box17503_6_gram242_run : box17503_6_gram240_right.bind (run row17503Orientation.signs 16 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031) = box17503_6_gram242_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031 box17503_6_gram242_run0_eq (box17503_6_gram242_run8_eq)

def box17503_6_gram242 : Tree 11 := .close 16 0x927697a192a172a1a25121a051a8a285a94182a0512050a8918484a1a0818031
private theorem box17503_6_gram242_checked : box17503_6_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram240_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram242_run (by decide +kernel)

def box17503_6_gram240 : Tree 11 := .split 5 0xa04140314381a28584a1 1 8 (160261277774816) box17503_6_gram241 box17503_6_gram242
private theorem box17503_6_gram240_checked : box17503_6_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram239_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram240_run box17503_6_gram240_left_eq box17503_6_gram240_right_eq box17503_6_gram241_checked box17503_6_gram242_checked

private def box17503_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram239_right.bind (run row17503Orientation.signs 5 0x75a15183a03153a8a381))).map Grid.toRows)
private def box17503_6_gram243_run0 : Option (Grid 11) := box17503_6_gram243_run0Rows.map Grid.ofRows
private theorem box17503_6_gram243_run0_eq : (box17503_6_gram239_right.bind (run row17503Orientation.signs 5 0x75a15183a03153a8a381)) = box17503_6_gram243_run0 := by decide +kernel

private theorem box17503_6_gram243_run : box17503_6_gram239_right.bind (run row17503Orientation.signs 5 0x75a15183a03153a8a381) = box17503_6_gram243_run0 :=
  box17503_6_gram243_run0_eq

private def box17503_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram243_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram243_left : Option (Grid 11) := box17503_6_gram243_leftRows.map Grid.ofRows
private theorem box17503_6_gram243_left_eq : splitChild? row17503Orientation.signs box17503_6_gram243_run0 0 0 1 8 (160261277774816) false = box17503_6_gram243_left := by decide +kernel

private def box17503_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram243_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram243_right : Option (Grid 11) := box17503_6_gram243_rightRows.map Grid.ofRows
private theorem box17503_6_gram243_right_eq : splitChild? row17503Orientation.signs box17503_6_gram243_run0 0 0 1 8 (160261277774816) true = box17503_6_gram243_right := by decide +kernel

private def box17503_6_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram243_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram244_run0 : Option (Grid 11) := box17503_6_gram244_run0Rows.map Grid.ofRows
private theorem box17503_6_gram244_run0_eq : (box17503_6_gram243_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_6_gram244_run0 := by decide +kernel

private def box17503_6_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram244_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_6_gram244_run8 : Option (Grid 11) := box17503_6_gram244_run8Rows.map Grid.ofRows
private theorem box17503_6_gram244_run8_eq : (box17503_6_gram244_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_6_gram244_run8 := by decide +kernel

private theorem box17503_6_gram244_run : box17503_6_gram243_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_6_gram244_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_6_gram244_run0_eq (box17503_6_gram244_run8_eq)

def box17503_6_gram244 : Tree 11 := .close 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_6_gram244_checked : box17503_6_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram243_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram244_run (by decide +kernel)

private def box17503_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram243_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram245_run0 : Option (Grid 11) := box17503_6_gram245_run0Rows.map Grid.ofRows
private theorem box17503_6_gram245_run0_eq : (box17503_6_gram243_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031)) = box17503_6_gram245_run0 := by decide +kernel

private def box17503_6_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram245_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a8))).map Grid.toRows)
private def box17503_6_gram245_run8 : Option (Grid 11) := box17503_6_gram245_run8Rows.map Grid.ofRows
private theorem box17503_6_gram245_run8_eq : (box17503_6_gram245_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a941215051a8)) = box17503_6_gram245_run8 := by decide +kernel

private def box17503_6_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram245_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_6_gram245_run16 : Option (Grid 11) := box17503_6_gram245_run16Rows.map Grid.ofRows
private theorem box17503_6_gram245_run16_eq : (box17503_6_gram245_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_6_gram245_run16 := by decide +kernel

private theorem box17503_6_gram245_run : box17503_6_gram243_right.bind (run row17503Orientation.signs 17 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031) = box17503_6_gram245_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031 box17503_6_gram245_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a172a1a251a941215051a8 box17503_6_gram245_run8_eq (box17503_6_gram245_run16_eq))

def box17503_6_gram245 : Tree 11 := .close 17 0xa21021a9927697a172a1a251a941215051a850a85187918487a384a1a381a0818031
private theorem box17503_6_gram245_checked : box17503_6_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram243_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram245_run (by decide +kernel)

def box17503_6_gram243 : Tree 11 := .split 5 0x75a15183a03153a8a381 1 8 (160261277774816) box17503_6_gram244 box17503_6_gram245
private theorem box17503_6_gram243_checked : box17503_6_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram239_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram243_run box17503_6_gram243_left_eq box17503_6_gram243_right_eq box17503_6_gram244_checked box17503_6_gram245_checked

def box17503_6_gram239 : Tree 11 := .split 1 0x75a1 8 10 (-133628207861628) box17503_6_gram240 box17503_6_gram243
private theorem box17503_6_gram239_checked : box17503_6_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram238_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram239_run box17503_6_gram239_left_eq box17503_6_gram239_right_eq box17503_6_gram240_checked box17503_6_gram243_checked

private def box17503_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1))).map Grid.toRows)
private def box17503_6_gram246_run0 : Option (Grid 11) := box17503_6_gram246_run0Rows.map Grid.ofRows
private theorem box17503_6_gram246_run0_eq : (box17503_6_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1)) = box17503_6_gram246_run0 := by decide +kernel

private theorem box17503_6_gram246_run : box17503_6_gram238_right.bind (run row17503Orientation.signs 5 0x4031438191a451a484a1) = box17503_6_gram246_run0 :=
  box17503_6_gram246_run0_eq

private def box17503_6_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram246_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram246_left : Option (Grid 11) := box17503_6_gram246_leftRows.map Grid.ofRows
private theorem box17503_6_gram246_left_eq : splitChild? row17503Orientation.signs box17503_6_gram246_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram246_left := by decide +kernel

private def box17503_6_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram246_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram246_right : Option (Grid 11) := box17503_6_gram246_rightRows.map Grid.ofRows
private theorem box17503_6_gram246_right_eq : splitChild? row17503Orientation.signs box17503_6_gram246_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram246_right := by decide +kernel

private def box17503_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram246_left.bind (run row17503Orientation.signs 8 0xa0414031504354a14381a94153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_6_gram247_run0 : Option (Grid 11) := box17503_6_gram247_run0Rows.map Grid.ofRows
private theorem box17503_6_gram247_run0_eq : (box17503_6_gram246_left.bind (run row17503Orientation.signs 8 0xa0414031504354a14381a94153a891a851a882a5a28584a1)) = box17503_6_gram247_run0 := by decide +kernel

private def box17503_6_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram247_run0.bind (run row17503Orientation.signs 4 0xa0414031504354a1))).map Grid.toRows)
private def box17503_6_gram247_run8 : Option (Grid 11) := box17503_6_gram247_run8Rows.map Grid.ofRows
private theorem box17503_6_gram247_run8_eq : (box17503_6_gram247_run0.bind (run row17503Orientation.signs 4 0xa0414031504354a1)) = box17503_6_gram247_run8 := by decide +kernel

private theorem box17503_6_gram247_run : box17503_6_gram246_left.bind (run row17503Orientation.signs 12 0xa0414031504354a14381a94153a891a851a882a5a28584a1) = box17503_6_gram247_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa0414031504354a14381a94153a891a851a882a5a28584a1 box17503_6_gram247_run0_eq (box17503_6_gram247_run8_eq)

private def box17503_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram247_run8 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram247_left : Option (Grid 11) := box17503_6_gram247_leftRows.map Grid.ofRows
private theorem box17503_6_gram247_left_eq : splitChild? row17503Orientation.signs box17503_6_gram247_run8 0 0 1 8 (160261277774816) false = box17503_6_gram247_left := by decide +kernel

private def box17503_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram247_run8 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram247_right : Option (Grid 11) := box17503_6_gram247_rightRows.map Grid.ofRows
private theorem box17503_6_gram247_right_eq : splitChild? row17503Orientation.signs box17503_6_gram247_run8 0 0 1 8 (160261277774816) true = box17503_6_gram247_right := by decide +kernel

private def box17503_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram247_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a8a28597a182a021a0512050a8a381a0818031))).map Grid.toRows)
private def box17503_6_gram248_run0 : Option (Grid 11) := box17503_6_gram248_run0Rows.map Grid.ofRows
private theorem box17503_6_gram248_run0_eq : (box17503_6_gram247_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a8a28597a182a021a0512050a8a381a0818031)) = box17503_6_gram248_run0 := by decide +kernel

private def box17503_6_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram248_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a8a285))).map Grid.toRows)
private def box17503_6_gram248_run8 : Option (Grid 11) := box17503_6_gram248_run8Rows.map Grid.ofRows
private theorem box17503_6_gram248_run8_eq : (box17503_6_gram248_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a851a8a285)) = box17503_6_gram248_run8 := by decide +kernel

private def box17503_6_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram248_run8.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_6_gram248_run16 : Option (Grid 11) := box17503_6_gram248_run16Rows.map Grid.ofRows
private theorem box17503_6_gram248_run16_eq : (box17503_6_gram248_run8.bind (run row17503Orientation.signs 1 0x9276)) = box17503_6_gram248_run16 := by decide +kernel

private theorem box17503_6_gram248_run : box17503_6_gram247_left.bind (run row17503Orientation.signs 17 0x927692a172a1a2512130321032a851a8a28597a182a021a0512050a8a381a0818031) = box17503_6_gram248_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x927692a172a1a2512130321032a851a8a28597a182a021a0512050a8a381a0818031 box17503_6_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x927692a172a1a2512130321032a851a8a285 box17503_6_gram248_run8_eq (box17503_6_gram248_run16_eq))

def box17503_6_gram248 : Tree 11 := .close 17 0x927692a172a1a2512130321032a851a8a28597a182a021a0512050a8a381a0818031
private theorem box17503_6_gram248_checked : box17503_6_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram248_run (by decide +kernel)

private def box17503_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram247_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8748387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_6_gram249_run0 : Option (Grid 11) := box17503_6_gram249_run0Rows.map Grid.ofRows
private theorem box17503_6_gram249_run0_eq : (box17503_6_gram247_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8748387a184a1a3814381a08184318031)) = box17503_6_gram249_run0 := by decide +kernel

private def box17503_6_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram249_run8 : Option (Grid 11) := box17503_6_gram249_run8Rows.map Grid.ofRows
private theorem box17503_6_gram249_run8_eq : (box17503_6_gram249_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8)) = box17503_6_gram249_run8 := by decide +kernel

private def box17503_6_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a1))).map Grid.toRows)
private def box17503_6_gram249_run16 : Option (Grid 11) := box17503_6_gram249_run16Rows.map Grid.ofRows
private theorem box17503_6_gram249_run16_eq : (box17503_6_gram249_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a1)) = box17503_6_gram249_run16 := by decide +kernel

private def box17503_6_gram249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1))).map Grid.toRows)
private def box17503_6_gram249_run24 : Option (Grid 11) := box17503_6_gram249_run24Rows.map Grid.ofRows
private theorem box17503_6_gram249_run24_eq : (box17503_6_gram249_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1)) = box17503_6_gram249_run24 := by decide +kernel

private def box17503_6_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a2517251))).map Grid.toRows)
private def box17503_6_gram249_run32 : Option (Grid 11) := box17503_6_gram249_run32Rows.map Grid.ofRows
private theorem box17503_6_gram249_run32_eq : (box17503_6_gram249_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a2517251)) = box17503_6_gram249_run32 := by decide +kernel

private def box17503_6_gram249_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a25172514251))).map Grid.toRows)
private def box17503_6_gram249_run40 : Option (Grid 11) := box17503_6_gram249_run40Rows.map Grid.ofRows
private theorem box17503_6_gram249_run40_eq : (box17503_6_gram249_run32.bind (run row17503Orientation.signs 8 0xa21021a99276a285824342a1a25172514251)) = box17503_6_gram249_run40 := by decide +kernel

private def box17503_6_gram249_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram249_run40.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_6_gram249_run48 : Option (Grid 11) := box17503_6_gram249_run48Rows.map Grid.ofRows
private theorem box17503_6_gram249_run48_eq : (box17503_6_gram249_run40.bind (run row17503Orientation.signs 1 0xa210)) = box17503_6_gram249_run48 := by decide +kernel

private theorem box17503_6_gram249_run : box17503_6_gram247_right.bind (run row17503Orientation.signs 49 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8748387a184a1a3814381a08184318031) = box17503_6_gram249_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8748387a184a1a3814381a08184318031 box17503_6_gram249_run0_eq (run_from_eq row17503Orientation.signs 8 33 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8 box17503_6_gram249_run8_eq (run_from_eq row17503Orientation.signs 8 25 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a1 box17503_6_gram249_run16_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1 box17503_6_gram249_run24_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a2517251 box17503_6_gram249_run32_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a285824342a1a25172514251 box17503_6_gram249_run40_eq (box17503_6_gram249_run48_eq))))))

def box17503_6_gram249 : Tree 11 := .close 49 0xa21021a99276a285824342a1a2517251425121a032104296927675a192a1a251725121a051a8519864a7954375a174a154a1a0414031519871a4954397a174a154a193814381a941512053a891a851a850a8748387a184a1a3814381a08184318031
private theorem box17503_6_gram249_checked : box17503_6_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram247_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram249_run (by decide +kernel)

def box17503_6_gram247 : Tree 11 := .split 12 0xa0414031504354a14381a94153a891a851a882a5a28584a1 1 8 (160261277774816) box17503_6_gram248 box17503_6_gram249
private theorem box17503_6_gram247_checked : box17503_6_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram246_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram247_run box17503_6_gram247_left_eq box17503_6_gram247_right_eq box17503_6_gram248_checked box17503_6_gram249_checked

private def box17503_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram246_right.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_6_gram250_run0 : Option (Grid 11) := box17503_6_gram250_run0Rows.map Grid.ofRows
private theorem box17503_6_gram250_run0_eq : (box17503_6_gram246_right.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_6_gram250_run0 := by decide +kernel

private theorem box17503_6_gram250_run : box17503_6_gram246_right.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_6_gram250_run0 :=
  box17503_6_gram250_run0_eq

private def box17503_6_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram250_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram250_left : Option (Grid 11) := box17503_6_gram250_leftRows.map Grid.ofRows
private theorem box17503_6_gram250_left_eq : splitChild? row17503Orientation.signs box17503_6_gram250_run0 0 0 1 8 (160261277774816) false = box17503_6_gram250_left := by decide +kernel

private def box17503_6_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram250_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram250_right : Option (Grid 11) := box17503_6_gram250_rightRows.map Grid.ofRows
private theorem box17503_6_gram250_right_eq : splitChild? row17503Orientation.signs box17503_6_gram250_run0 0 0 1 8 (160261277774816) true = box17503_6_gram250_right := by decide +kernel

private def box17503_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram250_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a981a25182a0215051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram251_run0 : Option (Grid 11) := box17503_6_gram251_run0Rows.map Grid.ofRows
private theorem box17503_6_gram251_run0_eq : (box17503_6_gram250_left.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a981a25182a0215051a850a8918487a384a1a381a0818031)) = box17503_6_gram251_run0 := by decide +kernel

private def box17503_6_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram251_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a981a25182a02150))).map Grid.toRows)
private def box17503_6_gram251_run8 : Option (Grid 11) := box17503_6_gram251_run8Rows.map Grid.ofRows
private theorem box17503_6_gram251_run8_eq : (box17503_6_gram251_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a192a172a1a981a25182a02150)) = box17503_6_gram251_run8 := by decide +kernel

private def box17503_6_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram251_run8.bind (run row17503Orientation.signs 5 0x219882a721a772969276))).map Grid.toRows)
private def box17503_6_gram251_run16 : Option (Grid 11) := box17503_6_gram251_run16Rows.map Grid.ofRows
private theorem box17503_6_gram251_run16_eq : (box17503_6_gram251_run8.bind (run row17503Orientation.signs 5 0x219882a721a772969276)) = box17503_6_gram251_run16 := by decide +kernel

private theorem box17503_6_gram251_run : box17503_6_gram250_left.bind (run row17503Orientation.signs 21 0x219882a721a772969276a28597a192a172a1a981a25182a0215051a850a8918487a384a1a381a0818031) = box17503_6_gram251_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x219882a721a772969276a28597a192a172a1a981a25182a0215051a850a8918487a384a1a381a0818031 box17503_6_gram251_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x219882a721a772969276a28597a192a172a1a981a25182a02150 box17503_6_gram251_run8_eq (box17503_6_gram251_run16_eq))

def box17503_6_gram251 : Tree 11 := .close 21 0x219882a721a772969276a28597a192a172a1a981a25182a0215051a850a8918487a384a1a381a0818031
private theorem box17503_6_gram251_checked : box17503_6_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram250_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram251_run (by decide +kernel)

private def box17503_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram250_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a891a851a887a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram252_run0 : Option (Grid 11) := box17503_6_gram252_run0Rows.map Grid.ofRows
private theorem box17503_6_gram252_run0_eq : (box17503_6_gram250_right.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a891a851a887a384a140a1a381a0818031)) = box17503_6_gram252_run0 := by decide +kernel

private def box17503_6_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram252_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a8))).map Grid.toRows)
private def box17503_6_gram252_run8 : Option (Grid 11) := box17503_6_gram252_run8Rows.map Grid.ofRows
private theorem box17503_6_gram252_run8_eq : (box17503_6_gram252_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a8)) = box17503_6_gram252_run8 := by decide +kernel

private def box17503_6_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram252_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a1))).map Grid.toRows)
private def box17503_6_gram252_run16 : Option (Grid 11) := box17503_6_gram252_run16Rows.map Grid.ofRows
private theorem box17503_6_gram252_run16_eq : (box17503_6_gram252_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a1)) = box17503_6_gram252_run16 := by decide +kernel

private def box17503_6_gram252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram252_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a0))).map Grid.toRows)
private def box17503_6_gram252_run24 : Option (Grid 11) := box17503_6_gram252_run24Rows.map Grid.ofRows
private theorem box17503_6_gram252_run24_eq : (box17503_6_gram252_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a0)) = box17503_6_gram252_run24 := by decide +kernel

private def box17503_6_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram252_run24.bind (run row17503Orientation.signs 7 0x429882a742a772969276a28597a1))).map Grid.toRows)
private def box17503_6_gram252_run32 : Option (Grid 11) := box17503_6_gram252_run32Rows.map Grid.ofRows
private theorem box17503_6_gram252_run32_eq : (box17503_6_gram252_run24.bind (run row17503Orientation.signs 7 0x429882a742a772969276a28597a1)) = box17503_6_gram252_run32 := by decide +kernel

private theorem box17503_6_gram252_run : box17503_6_gram250_right.bind (run row17503Orientation.signs 39 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a891a851a887a384a140a1a381a0818031) = box17503_6_gram252_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a891a851a887a384a140a1a381a0818031 box17503_6_gram252_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a8 box17503_6_gram252_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a1 box17503_6_gram252_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a0 box17503_6_gram252_run24_eq (box17503_6_gram252_run32_eq))))

def box17503_6_gram252 : Tree 11 := .close 39 0x429882a742a772969276a28597a187a174a192a172a142a1a25182a042a021a0a98051a85198a2859084954354a190a1748193814381a941904182a053a891a851a887a384a140a1a381a0818031
private theorem box17503_6_gram252_checked : box17503_6_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram250_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram252_run (by decide +kernel)

def box17503_6_gram250 : Tree 11 := .split 2 0xa031a381 1 8 (160261277774816) box17503_6_gram251 box17503_6_gram252
private theorem box17503_6_gram250_checked : box17503_6_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram246_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram250_run box17503_6_gram250_left_eq box17503_6_gram250_right_eq box17503_6_gram251_checked box17503_6_gram252_checked

def box17503_6_gram246 : Tree 11 := .split 5 0x4031438191a451a484a1 8 10 (-133628207861628) box17503_6_gram247 box17503_6_gram250
private theorem box17503_6_gram246_checked : box17503_6_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram238_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram246_run box17503_6_gram246_left_eq box17503_6_gram246_right_eq box17503_6_gram247_checked box17503_6_gram250_checked

def box17503_6_gram238 : Tree 11 := .split 1 0x51a8 1 10 (82749342637072) box17503_6_gram239 box17503_6_gram246
private theorem box17503_6_gram238_checked : box17503_6_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram237_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram238_run box17503_6_gram238_left_eq box17503_6_gram238_right_eq box17503_6_gram239_checked box17503_6_gram246_checked

private def box17503_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram237_right.bind (run row17503Orientation.signs 4 0x91a8a08184318031))).map Grid.toRows)
private def box17503_6_gram253_run0 : Option (Grid 11) := box17503_6_gram253_run0Rows.map Grid.ofRows
private theorem box17503_6_gram253_run0_eq : (box17503_6_gram237_right.bind (run row17503Orientation.signs 4 0x91a8a08184318031)) = box17503_6_gram253_run0 := by decide +kernel

private theorem box17503_6_gram253_run : box17503_6_gram237_right.bind (run row17503Orientation.signs 4 0x91a8a08184318031) = box17503_6_gram253_run0 :=
  box17503_6_gram253_run0_eq

private def box17503_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram253_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram253_left : Option (Grid 11) := box17503_6_gram253_leftRows.map Grid.ofRows
private theorem box17503_6_gram253_left_eq : splitChild? row17503Orientation.signs box17503_6_gram253_run0 0 0 1 10 (82749342637072) false = box17503_6_gram253_left := by decide +kernel

private def box17503_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram253_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram253_right : Option (Grid 11) := box17503_6_gram253_rightRows.map Grid.ofRows
private theorem box17503_6_gram253_right_eq : splitChild? row17503Orientation.signs box17503_6_gram253_run0 0 0 1 10 (82749342637072) true = box17503_6_gram253_right := by decide +kernel

private def box17503_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram253_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1))).map Grid.toRows)
private def box17503_6_gram254_run0 : Option (Grid 11) := box17503_6_gram254_run0Rows.map Grid.ofRows
private theorem box17503_6_gram254_run0_eq : (box17503_6_gram253_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1)) = box17503_6_gram254_run0 := by decide +kernel

private theorem box17503_6_gram254_run : box17503_6_gram253_left.bind (run row17503Orientation.signs 6 0xa04140314381904184a140a1) = box17503_6_gram254_run0 :=
  box17503_6_gram254_run0_eq

private def box17503_6_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram254_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram254_left : Option (Grid 11) := box17503_6_gram254_leftRows.map Grid.ofRows
private theorem box17503_6_gram254_left_eq : splitChild? row17503Orientation.signs box17503_6_gram254_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram254_left := by decide +kernel

private def box17503_6_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram254_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram254_right : Option (Grid 11) := box17503_6_gram254_rightRows.map Grid.ofRows
private theorem box17503_6_gram254_right_eq : splitChild? row17503Orientation.signs box17503_6_gram254_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram254_right := by decide +kernel

private def box17503_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram254_left.bind (run row17503Orientation.signs 8 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a041403197a14381a94191a851a8a28584a1a081))).map Grid.toRows)
private def box17503_6_gram255_run0 : Option (Grid 11) := box17503_6_gram255_run0Rows.map Grid.ofRows
private theorem box17503_6_gram255_run0_eq : (box17503_6_gram254_left.bind (run row17503Orientation.signs 8 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a041403197a14381a94191a851a8a28584a1a081)) = box17503_6_gram255_run0 := by decide +kernel

private def box17503_6_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram255_run0.bind (run row17503Orientation.signs 8 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a0414031))).map Grid.toRows)
private def box17503_6_gram255_run8 : Option (Grid 11) := box17503_6_gram255_run8Rows.map Grid.ofRows
private theorem box17503_6_gram255_run8_eq : (box17503_6_gram255_run0.bind (run row17503Orientation.signs 8 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a0414031)) = box17503_6_gram255_run8 := by decide +kernel

private def box17503_6_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram255_run8.bind (run row17503Orientation.signs 7 0x729692a1a271321053a8729654a1))).map Grid.toRows)
private def box17503_6_gram255_run16 : Option (Grid 11) := box17503_6_gram255_run16Rows.map Grid.ofRows
private theorem box17503_6_gram255_run16_eq : (box17503_6_gram255_run8.bind (run row17503Orientation.signs 7 0x729692a1a271321053a8729654a1)) = box17503_6_gram255_run16 := by decide +kernel

private theorem box17503_6_gram255_run : box17503_6_gram254_left.bind (run row17503Orientation.signs 23 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a041403197a14381a94191a851a8a28584a1a081) = box17503_6_gram255_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a041403197a14381a94191a851a8a28584a1a081 box17503_6_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a0414031 box17503_6_gram255_run8_eq (box17503_6_gram255_run16_eq))

private def box17503_6_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram255_run16 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram255_left : Option (Grid 11) := box17503_6_gram255_leftRows.map Grid.ofRows
private theorem box17503_6_gram255_left_eq : splitChild? row17503Orientation.signs box17503_6_gram255_run16 0 0 1 8 (184904952186484) false = box17503_6_gram255_left := by decide +kernel

private def box17503_6_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram255_run16 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram255_right : Option (Grid 11) := box17503_6_gram255_rightRows.map Grid.ofRows
private theorem box17503_6_gram255_right_eq : splitChild? row17503Orientation.signs box17503_6_gram255_run16 0 0 1 8 (184904952186484) true = box17503_6_gram255_right := by decide +kernel

private def box17503_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram255_left.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a8519882a59543a38193814381a081a2718031))).map Grid.toRows)
private def box17503_6_gram256_run0 : Option (Grid 11) := box17503_6_gram256_run0Rows.map Grid.ofRows
private theorem box17503_6_gram256_run0_eq : (box17503_6_gram255_left.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a8519882a59543a38193814381a081a2718031)) = box17503_6_gram256_run0 := by decide +kernel

private def box17503_6_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram256_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a85198))).map Grid.toRows)
private def box17503_6_gram256_run8 : Option (Grid 11) := box17503_6_gram256_run8Rows.map Grid.ofRows
private theorem box17503_6_gram256_run8_eq : (box17503_6_gram256_run0.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a85198)) = box17503_6_gram256_run8 := by decide +kernel

private def box17503_6_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram256_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251))).map Grid.toRows)
private def box17503_6_gram256_run16 : Option (Grid 11) := box17503_6_gram256_run16Rows.map Grid.ofRows
private theorem box17503_6_gram256_run16_eq : (box17503_6_gram256_run8.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251)) = box17503_6_gram256_run16 := by decide +kernel

private def box17503_6_gram256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram256_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a8))).map Grid.toRows)
private def box17503_6_gram256_run24 : Option (Grid 11) := box17503_6_gram256_run24Rows.map Grid.ofRows
private theorem box17503_6_gram256_run24_eq : (box17503_6_gram256_run16.bind (run row17503Orientation.signs 8 0xa271a25121305120321021a932a850a8)) = box17503_6_gram256_run24 := by decide +kernel

private theorem box17503_6_gram256_run : box17503_6_gram255_left.bind (run row17503Orientation.signs 32 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a8519882a59543a38193814381a081a2718031) = box17503_6_gram256_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a8519882a59543a38193814381a081a2718031 box17503_6_gram256_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a85198 box17503_6_gram256_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251 box17503_6_gram256_run16_eq (box17503_6_gram256_run24_eq)))

def box17503_6_gram256 : Tree 11 := .close 32 0xa271a25121305120321021a932a850a87296927682a5a28592a172a1a271a251a341a0418231403121a032a851a8519882a59543a38193814381a081a2718031
private theorem box17503_6_gram256_checked : box17503_6_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram255_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram256_run (by decide +kernel)

private def box17503_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram255_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251213032a8519882a5a3849184954384a1a38193814381a2718431))).map Grid.toRows)
private def box17503_6_gram257_run0 : Option (Grid 11) := box17503_6_gram257_run0Rows.map Grid.ofRows
private theorem box17503_6_gram257_run0_eq : (box17503_6_gram255_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251213032a8519882a5a3849184954384a1a38193814381a2718431)) = box17503_6_gram257_run0 := by decide +kernel

private def box17503_6_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram257_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251213032a8519882a5a384))).map Grid.toRows)
private def box17503_6_gram257_run8 : Option (Grid 11) := box17503_6_gram257_run8Rows.map Grid.ofRows
private theorem box17503_6_gram257_run8_eq : (box17503_6_gram257_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251213032a8519882a5a384)) = box17503_6_gram257_run8 := by decide +kernel

private def box17503_6_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram257_run8.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_6_gram257_run16 : Option (Grid 11) := box17503_6_gram257_run16Rows.map Grid.ofRows
private theorem box17503_6_gram257_run16_eq : (box17503_6_gram257_run8.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_6_gram257_run16 := by decide +kernel

private theorem box17503_6_gram257_run : box17503_6_gram255_right.bind (run row17503Orientation.signs 18 0x927697a192a172a1a251213032a8519882a5a3849184954384a1a38193814381a2718431) = box17503_6_gram257_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x927697a192a172a1a251213032a8519882a5a3849184954384a1a38193814381a2718431 box17503_6_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a251213032a8519882a5a384 box17503_6_gram257_run8_eq (box17503_6_gram257_run16_eq))

def box17503_6_gram257 : Tree 11 := .close 18 0x927697a192a172a1a251213032a8519882a5a3849184954384a1a38193814381a2718431
private theorem box17503_6_gram257_checked : box17503_6_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram255_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram257_run (by decide +kernel)

def box17503_6_gram255 : Tree 11 := .split 23 0x729692a1a271321053a8729654a192a121a05120a31050a8a341a041403197a14381a94191a851a8a28584a1a081 1 8 (184904952186484) box17503_6_gram256 box17503_6_gram257
private theorem box17503_6_gram255_checked : box17503_6_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram254_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram255_run box17503_6_gram255_left_eq box17503_6_gram255_right_eq box17503_6_gram256_checked box17503_6_gram257_checked

private def box17503_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram254_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_6_gram258_run0 : Option (Grid 11) := box17503_6_gram258_run0Rows.map Grid.ofRows
private theorem box17503_6_gram258_run0_eq : (box17503_6_gram254_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_6_gram258_run0 := by decide +kernel

private theorem box17503_6_gram258_run : box17503_6_gram254_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_6_gram258_run0 :=
  box17503_6_gram258_run0_eq

private def box17503_6_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram258_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram258_left : Option (Grid 11) := box17503_6_gram258_leftRows.map Grid.ofRows
private theorem box17503_6_gram258_left_eq : splitChild? row17503Orientation.signs box17503_6_gram258_run0 0 0 1 8 (184904952186484) false = box17503_6_gram258_left := by decide +kernel

private def box17503_6_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram258_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram258_right : Option (Grid 11) := box17503_6_gram258_rightRows.map Grid.ofRows
private theorem box17503_6_gram258_right_eq : splitChild? row17503Orientation.signs box17503_6_gram258_run0 0 0 1 8 (184904952186484) true = box17503_6_gram258_right := by decide +kernel

private def box17503_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram258_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a0512053a851a850a884a190a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram259_run0 : Option (Grid 11) := box17503_6_gram259_run0Rows.map Grid.ofRows
private theorem box17503_6_gram259_run0_eq : (box17503_6_gram258_left.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a0512053a851a850a884a190a1a381a0818031)) = box17503_6_gram259_run0 := by decide +kernel

private def box17503_6_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram259_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a05120))).map Grid.toRows)
private def box17503_6_gram259_run8 : Option (Grid 11) := box17503_6_gram259_run8Rows.map Grid.ofRows
private theorem box17503_6_gram259_run8_eq : (box17503_6_gram259_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a05120)) = box17503_6_gram259_run8 := by decide +kernel

private def box17503_6_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram259_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a2514031))).map Grid.toRows)
private def box17503_6_gram259_run16 : Option (Grid 11) := box17503_6_gram259_run16Rows.map Grid.ofRows
private theorem box17503_6_gram259_run16_eq : (box17503_6_gram259_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a25121a09276908472a1a2514031)) = box17503_6_gram259_run16 := by decide +kernel

private def box17503_6_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram259_run16.bind (run row17503Orientation.signs 4 0x809490a2a0929052))).map Grid.toRows)
private def box17503_6_gram259_run24 : Option (Grid 11) := box17503_6_gram259_run24Rows.map Grid.ofRows
private theorem box17503_6_gram259_run24_eq : (box17503_6_gram259_run16.bind (run row17503Orientation.signs 4 0x809490a2a0929052)) = box17503_6_gram259_run24 := by decide +kernel

private theorem box17503_6_gram259_run : box17503_6_gram258_left.bind (run row17503Orientation.signs 28 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a0512053a851a850a884a190a1a381a0818031) = box17503_6_gram259_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a0512053a851a850a884a190a1a381a0818031 box17503_6_gram259_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a05120 box17503_6_gram259_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2a092905292a1a25121a09276908472a1a2514031 box17503_6_gram259_run16_eq (box17503_6_gram259_run24_eq)))

def box17503_6_gram259 : Tree 11 := .close 28 0x809490a2a092905292a1a25121a09276908472a1a251403151a871a4745375a154a1438121a0512053a851a850a884a190a1a381a0818031
private theorem box17503_6_gram259_checked : box17503_6_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram258_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram259_run (by decide +kernel)

private def box17503_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram258_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8a38193814381a08184318031))).map Grid.toRows)
private def box17503_6_gram260_run0 : Option (Grid 11) := box17503_6_gram260_run0Rows.map Grid.ofRows
private theorem box17503_6_gram260_run0_eq : (box17503_6_gram258_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8a38193814381a08184318031)) = box17503_6_gram260_run0 := by decide +kernel

private def box17503_6_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram260_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a8))).map Grid.toRows)
private def box17503_6_gram260_run8 : Option (Grid 11) := box17503_6_gram260_run8Rows.map Grid.ofRows
private theorem box17503_6_gram260_run8_eq : (box17503_6_gram260_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a8)) = box17503_6_gram260_run8 := by decide +kernel

private def box17503_6_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram260_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1))).map Grid.toRows)
private def box17503_6_gram260_run16 : Option (Grid 11) := box17503_6_gram260_run16Rows.map Grid.ofRows
private theorem box17503_6_gram260_run16_eq : (box17503_6_gram260_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a251823121a032105198954397a154a1)) = box17503_6_gram260_run16 := by decide +kernel

private def box17503_6_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram260_run16.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_6_gram260_run24 : Option (Grid 11) := box17503_6_gram260_run24Rows.map Grid.ofRows
private theorem box17503_6_gram260_run24_eq : (box17503_6_gram260_run16.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_6_gram260_run24 := by decide +kernel

private theorem box17503_6_gram260_run : box17503_6_gram258_right.bind (run row17503Orientation.signs 28 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8a38193814381a08184318031) = box17503_6_gram260_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8a38193814381a08184318031 box17503_6_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a8 box17503_6_gram260_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a1a251823121a032105198954397a154a1 box17503_6_gram260_run16_eq (box17503_6_gram260_run24_eq)))

def box17503_6_gram260 : Tree 11 := .close 28 0x21a77296a28592a1a251823121a032105198954397a154a1a251a941a041403121a0512053a891a851a850a8a38193814381a08184318031
private theorem box17503_6_gram260_checked : box17503_6_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram258_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram260_run (by decide +kernel)

def box17503_6_gram258 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (184904952186484) box17503_6_gram259 box17503_6_gram260
private theorem box17503_6_gram258_checked : box17503_6_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram254_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram258_run box17503_6_gram258_left_eq box17503_6_gram258_right_eq box17503_6_gram259_checked box17503_6_gram260_checked

def box17503_6_gram254 : Tree 11 := .split 6 0xa04140314381904184a140a1 8 10 (-133628207861628) box17503_6_gram255 box17503_6_gram258
private theorem box17503_6_gram254_checked : box17503_6_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram253_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram254_run box17503_6_gram254_left_eq box17503_6_gram254_right_eq box17503_6_gram255_checked box17503_6_gram258_checked

private def box17503_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram253_right.bind (run row17503Orientation.signs 8 0xa041403197a175a14381a94191a851a891a451a484a1a371))).map Grid.toRows)
private def box17503_6_gram261_run0 : Option (Grid 11) := box17503_6_gram261_run0Rows.map Grid.ofRows
private theorem box17503_6_gram261_run0_eq : (box17503_6_gram253_right.bind (run row17503Orientation.signs 8 0xa041403197a175a14381a94191a851a891a451a484a1a371)) = box17503_6_gram261_run0 := by decide +kernel

private def box17503_6_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram261_run0.bind (run row17503Orientation.signs 4 0xa041403197a175a1))).map Grid.toRows)
private def box17503_6_gram261_run8 : Option (Grid 11) := box17503_6_gram261_run8Rows.map Grid.ofRows
private theorem box17503_6_gram261_run8_eq : (box17503_6_gram261_run0.bind (run row17503Orientation.signs 4 0xa041403197a175a1)) = box17503_6_gram261_run8 := by decide +kernel

private theorem box17503_6_gram261_run : box17503_6_gram253_right.bind (run row17503Orientation.signs 12 0xa041403197a175a14381a94191a851a891a451a484a1a371) = box17503_6_gram261_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa041403197a175a14381a94191a851a891a451a484a1a371 box17503_6_gram261_run0_eq (box17503_6_gram261_run8_eq)

private def box17503_6_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram261_run8 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram261_left : Option (Grid 11) := box17503_6_gram261_leftRows.map Grid.ofRows
private theorem box17503_6_gram261_left_eq : splitChild? row17503Orientation.signs box17503_6_gram261_run8 0 0 8 10 (-133628207861628) false = box17503_6_gram261_left := by decide +kernel

private def box17503_6_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram261_run8 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram261_right : Option (Grid 11) := box17503_6_gram261_rightRows.map Grid.ofRows
private theorem box17503_6_gram261_right_eq : splitChild? row17503Orientation.signs box17503_6_gram261_run8 0 0 8 10 (-133628207861628) true = box17503_6_gram261_right := by decide +kernel

private def box17503_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram261_left.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a31053a891a851a8a285748387a184a1a081))).map Grid.toRows)
private def box17503_6_gram262_run0 : Option (Grid 11) := box17503_6_gram262_run0Rows.map Grid.ofRows
private theorem box17503_6_gram262_run0_eq : (box17503_6_gram261_left.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a31053a891a851a8a285748387a184a1a081)) = box17503_6_gram262_run0 := by decide +kernel

private def box17503_6_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram262_run0.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a310))).map Grid.toRows)
private def box17503_6_gram262_run8 : Option (Grid 11) := box17503_6_gram262_run8Rows.map Grid.ofRows
private theorem box17503_6_gram262_run8_eq : (box17503_6_gram262_run0.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a310)) = box17503_6_gram262_run8 := by decide +kernel

private def box17503_6_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram262_run8.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a49543))).map Grid.toRows)
private def box17503_6_gram262_run16 : Option (Grid 11) := box17503_6_gram262_run16Rows.map Grid.ofRows
private theorem box17503_6_gram262_run16_eq : (box17503_6_gram262_run8.bind (run row17503Orientation.signs 8 0x5198954354a1a0414031321064a953a85198729671a49543)) = box17503_6_gram262_run16 := by decide +kernel

private def box17503_6_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram262_run16.bind (run row17503Orientation.signs 4 0x5198954354a1a041))).map Grid.toRows)
private def box17503_6_gram262_run24 : Option (Grid 11) := box17503_6_gram262_run24Rows.map Grid.ofRows
private theorem box17503_6_gram262_run24_eq : (box17503_6_gram262_run16.bind (run row17503Orientation.signs 4 0x5198954354a1a041)) = box17503_6_gram262_run24 := by decide +kernel

private theorem box17503_6_gram262_run : box17503_6_gram261_left.bind (run row17503Orientation.signs 28 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a31053a891a851a8a285748387a184a1a081) = box17503_6_gram262_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a31053a891a851a8a285748387a184a1a081 box17503_6_gram262_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a310 box17503_6_gram262_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x5198954354a1a0414031321064a953a85198729671a49543 box17503_6_gram262_run16_eq (box17503_6_gram262_run24_eq)))

private def box17503_6_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram262_run24 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram262_left : Option (Grid 11) := box17503_6_gram262_leftRows.map Grid.ofRows
private theorem box17503_6_gram262_left_eq : splitChild? row17503Orientation.signs box17503_6_gram262_run24 0 0 1 8 (184904952186484) false = box17503_6_gram262_left := by decide +kernel

private def box17503_6_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram262_run24 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram262_right : Option (Grid 11) := box17503_6_gram262_rightRows.map Grid.ofRows
private theorem box17503_6_gram262_right_eq : splitChild? row17503Orientation.signs box17503_6_gram262_run24 0 0 1 8 (184904952186484) true = box17503_6_gram262_right := by decide +kernel

private def box17503_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram262_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a851987183954387a175a184a154a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram263_run0 : Option (Grid 11) := box17503_6_gram263_run0Rows.map Grid.ofRows
private theorem box17503_6_gram263_run0_eq : (box17503_6_gram262_left.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a851987183954387a175a184a154a193814381a0818031)) = box17503_6_gram263_run0 := by decide +kernel

private def box17503_6_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram263_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a8519871839543))).map Grid.toRows)
private def box17503_6_gram263_run8 : Option (Grid 11) := box17503_6_gram263_run8Rows.map Grid.ofRows
private theorem box17503_6_gram263_run8_eq : (box17503_6_gram263_run0.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a8519871839543)) = box17503_6_gram263_run8 := by decide +kernel

private def box17503_6_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram263_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a251))).map Grid.toRows)
private def box17503_6_gram263_run16 : Option (Grid 11) := box17503_6_gram263_run16Rows.map Grid.ofRows
private theorem box17503_6_gram263_run16_eq : (box17503_6_gram263_run8.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a251)) = box17503_6_gram263_run16 := by decide +kernel

private def box17503_6_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram263_run16.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a032105198))).map Grid.toRows)
private def box17503_6_gram263_run24 : Option (Grid 11) := box17503_6_gram263_run24Rows.map Grid.ofRows
private theorem box17503_6_gram263_run24_eq : (box17503_6_gram263_run16.bind (run row17503Orientation.signs 8 0x21a772969276a285824392a142a1a271a2517251425121a032105198)) = box17503_6_gram263_run24 := by decide +kernel

private def box17503_6_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram263_run24.bind (run row17503Orientation.signs 6 0x21a772969276a285824392a1))).map Grid.toRows)
private def box17503_6_gram263_run32 : Option (Grid 11) := box17503_6_gram263_run32Rows.map Grid.ofRows
private theorem box17503_6_gram263_run32_eq : (box17503_6_gram263_run24.bind (run row17503Orientation.signs 6 0x21a772969276a285824392a1)) = box17503_6_gram263_run32 := by decide +kernel

private theorem box17503_6_gram263_run : box17503_6_gram262_left.bind (run row17503Orientation.signs 38 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a851987183954387a175a184a154a193814381a0818031) = box17503_6_gram263_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a851987183954387a175a184a154a193814381a0818031 box17503_6_gram263_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a8519871839543 box17503_6_gram263_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a251 box17503_6_gram263_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a285824392a142a1a271a2517251425121a032105198 box17503_6_gram263_run24_eq (box17503_6_gram263_run32_eq))))

def box17503_6_gram263 : Tree 11 := .close 38 0x21a772969276a285824392a142a1a271a2517251425121a03210519872964276954397a154a192a14381a2517251a041403121a051a851987183954387a175a184a154a193814381a0818031
private theorem box17503_6_gram263_checked : box17503_6_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram262_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram263_run (by decide +kernel)

private def box17503_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram262_right.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a210421084a140a1a0818431))).map Grid.toRows)
private def box17503_6_gram264_run0 : Option (Grid 11) := box17503_6_gram264_run0Rows.map Grid.ofRows
private theorem box17503_6_gram264_run0_eq : (box17503_6_gram262_right.bind (run row17503Orientation.signs 8 0xa285824342a14381a25142a021a0a210421084a140a1a0818431)) = box17503_6_gram264_run0 := by decide +kernel

private def box17503_6_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram264_run0.bind (run row17503Orientation.signs 5 0xa285824342a14381a251))).map Grid.toRows)
private def box17503_6_gram264_run8 : Option (Grid 11) := box17503_6_gram264_run8Rows.map Grid.ofRows
private theorem box17503_6_gram264_run8_eq : (box17503_6_gram264_run0.bind (run row17503Orientation.signs 5 0xa285824342a14381a251)) = box17503_6_gram264_run8 := by decide +kernel

private theorem box17503_6_gram264_run : box17503_6_gram262_right.bind (run row17503Orientation.signs 13 0xa285824342a14381a25142a021a0a210421084a140a1a0818431) = box17503_6_gram264_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa285824342a14381a25142a021a0a210421084a140a1a0818431 box17503_6_gram264_run0_eq (box17503_6_gram264_run8_eq)

def box17503_6_gram264 : Tree 11 := .close 13 0xa285824342a14381a25142a021a0a210421084a140a1a0818431
private theorem box17503_6_gram264_checked : box17503_6_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram262_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram264_run (by decide +kernel)

def box17503_6_gram262 : Tree 11 := .split 28 0x5198954354a1a0414031321064a953a85198729671a4954374a154a192a193814381a94121a0a31053a891a851a8a285748387a184a1a081 1 8 (184904952186484) box17503_6_gram263 box17503_6_gram264
private theorem box17503_6_gram262_checked : box17503_6_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram261_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram262_run box17503_6_gram262_left_eq box17503_6_gram262_right_eq box17503_6_gram263_checked box17503_6_gram264_checked

private def box17503_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram261_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_6_gram265_run0 : Option (Grid 11) := box17503_6_gram265_run0Rows.map Grid.ofRows
private theorem box17503_6_gram265_run0_eq : (box17503_6_gram261_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_6_gram265_run0 := by decide +kernel

private theorem box17503_6_gram265_run : box17503_6_gram261_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_6_gram265_run0 :=
  box17503_6_gram265_run0_eq

private def box17503_6_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram265_run0 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram265_left : Option (Grid 11) := box17503_6_gram265_leftRows.map Grid.ofRows
private theorem box17503_6_gram265_left_eq : splitChild? row17503Orientation.signs box17503_6_gram265_run0 0 0 1 8 (184904952186484) false = box17503_6_gram265_left := by decide +kernel

private def box17503_6_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram265_run0 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram265_right : Option (Grid 11) := box17503_6_gram265_rightRows.map Grid.ofRows
private theorem box17503_6_gram265_right_eq : splitChild? row17503Orientation.signs box17503_6_gram265_run0 0 0 1 8 (184904952186484) true = box17503_6_gram265_right := by decide +kernel

private def box17503_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram265_left.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a041403151a85198954384a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram266_run0 : Option (Grid 11) := box17503_6_gram266_run0Rows.map Grid.ofRows
private theorem box17503_6_gram266_run0_eq : (box17503_6_gram265_left.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a041403151a85198954384a193814381a0818031)) = box17503_6_gram266_run0 := by decide +kernel

private def box17503_6_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram266_run0.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a0414031))).map Grid.toRows)
private def box17503_6_gram266_run8 : Option (Grid 11) := box17503_6_gram266_run8Rows.map Grid.ofRows
private theorem box17503_6_gram266_run8_eq : (box17503_6_gram266_run0.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a0414031)) = box17503_6_gram266_run8 := by decide +kernel

private def box17503_6_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram266_run8.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a49543))).map Grid.toRows)
private def box17503_6_gram266_run16 : Option (Grid 11) := box17503_6_gram266_run16Rows.map Grid.ofRows
private theorem box17503_6_gram266_run16_eq : (box17503_6_gram266_run8.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a49543)) = box17503_6_gram266_run16 := by decide +kernel

private def box17503_6_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram266_run16.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251))).map Grid.toRows)
private def box17503_6_gram266_run24 : Option (Grid 11) := box17503_6_gram266_run24Rows.map Grid.ofRows
private theorem box17503_6_gram266_run24_eq : (box17503_6_gram266_run16.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251)) = box17503_6_gram266_run24 := by decide +kernel

private def box17503_6_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram266_run24.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251))).map Grid.toRows)
private def box17503_6_gram266_run32 : Option (Grid 11) := box17503_6_gram266_run32Rows.map Grid.ofRows
private theorem box17503_6_gram266_run32_eq : (box17503_6_gram266_run24.bind (run row17503Orientation.signs 8 0x321021943254429342539243321021a942969276425392a142a1a2517251)) = box17503_6_gram266_run32 := by decide +kernel

private def box17503_6_gram266_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram266_run32.bind (run row17503Orientation.signs 7 0x3210219432544293425392433210))).map Grid.toRows)
private def box17503_6_gram266_run40 : Option (Grid 11) := box17503_6_gram266_run40Rows.map Grid.ofRows
private theorem box17503_6_gram266_run40_eq : (box17503_6_gram266_run32.bind (run row17503Orientation.signs 7 0x3210219432544293425392433210)) = box17503_6_gram266_run40 := by decide +kernel

private theorem box17503_6_gram266_run : box17503_6_gram265_left.bind (run row17503Orientation.signs 47 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a041403151a85198954384a193814381a0818031) = box17503_6_gram266_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a041403151a85198954384a193814381a0818031 box17503_6_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a0414031 box17503_6_gram266_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a49543 box17503_6_gram266_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251 box17503_6_gram266_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321021943254429342539243321021a942969276425392a142a1a2517251 box17503_6_gram266_run32_eq (box17503_6_gram266_run40_eq)))))

def box17503_6_gram266 : Tree 11 := .close 47 0x321021943254429342539243321021a942969276425392a142a1a2517251425121a0321064a775a174a154a1a251a041403121a053a851a8519871a4954374a154a1a38143817451a341a041403151a85198954384a193814381a0818031
private theorem box17503_6_gram266_checked : box17503_6_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram265_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram266_run (by decide +kernel)

private def box17503_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram265_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a851989184954384a1a38193814381a0818431))).map Grid.toRows)
private def box17503_6_gram267_run0 : Option (Grid 11) := box17503_6_gram267_run0Rows.map Grid.ofRows
private theorem box17503_6_gram267_run0_eq : (box17503_6_gram265_right.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a851989184954384a1a38193814381a0818431)) = box17503_6_gram267_run0 := by decide +kernel

private def box17503_6_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram267_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a85198))).map Grid.toRows)
private def box17503_6_gram267_run8 : Option (Grid 11) := box17503_6_gram267_run8Rows.map Grid.ofRows
private theorem box17503_6_gram267_run8_eq : (box17503_6_gram267_run0.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a85198)) = box17503_6_gram267_run8 := by decide +kernel

private def box17503_6_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram267_run8.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1))).map Grid.toRows)
private def box17503_6_gram267_run16 : Option (Grid 11) := box17503_6_gram267_run16Rows.map Grid.ofRows
private theorem box17503_6_gram267_run16_eq : (box17503_6_gram267_run8.bind (run row17503Orientation.signs 8 0x927692a172a1a2512130321032a8519882a5954354a1)) = box17503_6_gram267_run16 := by decide +kernel

private def box17503_6_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram267_run16.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_6_gram267_run24 : Option (Grid 11) := box17503_6_gram267_run24Rows.map Grid.ofRows
private theorem box17503_6_gram267_run24_eq : (box17503_6_gram267_run16.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_6_gram267_run24 := by decide +kernel

private theorem box17503_6_gram267_run : box17503_6_gram265_right.bind (run row17503Orientation.signs 27 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a851989184954384a1a38193814381a0818431) = box17503_6_gram267_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a851989184954384a1a38193814381a0818431 box17503_6_gram267_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a85198 box17503_6_gram267_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a2512130321032a8519882a5954354a1 box17503_6_gram267_run16_eq (box17503_6_gram267_run24_eq)))

def box17503_6_gram267 : Tree 11 := .close 27 0x927692a172a1a2512130321032a8519882a5954354a1a251a941a34121a0a21091a851a851989184954384a1a38193814381a0818431
private theorem box17503_6_gram267_checked : box17503_6_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram265_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram267_run (by decide +kernel)

def box17503_6_gram265 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (184904952186484) box17503_6_gram266 box17503_6_gram267
private theorem box17503_6_gram265_checked : box17503_6_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram261_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram265_run box17503_6_gram265_left_eq box17503_6_gram265_right_eq box17503_6_gram266_checked box17503_6_gram267_checked

def box17503_6_gram261 : Tree 11 := .split 12 0xa041403197a175a14381a94191a851a891a451a484a1a371 8 10 (-133628207861628) box17503_6_gram262 box17503_6_gram265
private theorem box17503_6_gram261_checked : box17503_6_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram253_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram261_run box17503_6_gram261_left_eq box17503_6_gram261_right_eq box17503_6_gram262_checked box17503_6_gram265_checked

def box17503_6_gram253 : Tree 11 := .split 4 0x91a8a08184318031 1 10 (82749342637072) box17503_6_gram254 box17503_6_gram261
private theorem box17503_6_gram253_checked : box17503_6_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram237_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram253_run box17503_6_gram253_left_eq box17503_6_gram253_right_eq box17503_6_gram254_checked box17503_6_gram261_checked

def box17503_6_gram237 : Tree 11 := .split 3 0x75a882a5a285 1 8 (172583114980650) box17503_6_gram238 box17503_6_gram253
theorem box17503_6_gram237_checked : box17503_6_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram236_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram237_run box17503_6_gram237_left_eq box17503_6_gram237_right_eq box17503_6_gram238_checked box17503_6_gram253_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
