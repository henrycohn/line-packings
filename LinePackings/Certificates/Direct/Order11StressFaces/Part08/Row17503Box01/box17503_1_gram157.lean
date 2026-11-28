module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_1_gram157_run : box17503_1_gram156_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram156_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram156_left

private def box17503_1_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram156_left 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram157_left : Option (Grid 11) := box17503_1_gram157_leftRows.map Grid.ofRows
private theorem box17503_1_gram157_left_eq : splitChild? row17503Orientation.signs box17503_1_gram156_left 0 0 8 10 (-117323378788146) false = box17503_1_gram157_left := by decide +kernel

private def box17503_1_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram156_left 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram157_right : Option (Grid 11) := box17503_1_gram157_rightRows.map Grid.ofRows
private theorem box17503_1_gram157_right_eq : splitChild? row17503Orientation.signs box17503_1_gram156_left 0 0 8 10 (-117323378788146) true = box17503_1_gram157_right := by decide +kernel

private def box17503_1_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram157_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_1_gram158_run0 : Option (Grid 11) := box17503_1_gram158_run0Rows.map Grid.ofRows
private theorem box17503_1_gram158_run0_eq : (box17503_1_gram157_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_1_gram158_run0 := by decide +kernel

private theorem box17503_1_gram158_run : box17503_1_gram157_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_1_gram158_run0 :=
  box17503_1_gram158_run0_eq

private def box17503_1_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram158_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram158_left : Option (Grid 11) := box17503_1_gram158_leftRows.map Grid.ofRows
private theorem box17503_1_gram158_left_eq : splitChild? row17503Orientation.signs box17503_1_gram158_run0 0 0 1 8 (170019590148610) false = box17503_1_gram158_left := by decide +kernel

private def box17503_1_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram158_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram158_right : Option (Grid 11) := box17503_1_gram158_rightRows.map Grid.ofRows
private theorem box17503_1_gram158_right_eq : splitChild? row17503Orientation.signs box17503_1_gram158_run0 0 0 1 8 (170019590148610) true = box17503_1_gram158_right := by decide +kernel

private def box17503_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram158_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031))).map Grid.toRows)
private def box17503_1_gram159_run0 : Option (Grid 11) := box17503_1_gram159_run0Rows.map Grid.ofRows
private theorem box17503_1_gram159_run0_eq : (box17503_1_gram158_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031)) = box17503_1_gram159_run0 := by decide +kernel

private theorem box17503_1_gram159_run : box17503_1_gram158_left.bind (run row17503Orientation.signs 7 0xa0414031438175a8518384a18031) = box17503_1_gram159_run0 :=
  box17503_1_gram159_run0_eq

private def box17503_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram159_run0 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram159_left : Option (Grid 11) := box17503_1_gram159_leftRows.map Grid.ofRows
private theorem box17503_1_gram159_left_eq : splitChild? row17503Orientation.signs box17503_1_gram159_run0 0 0 1 10 (52528307726316) false = box17503_1_gram159_left := by decide +kernel

private def box17503_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram159_run0 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram159_right : Option (Grid 11) := box17503_1_gram159_rightRows.map Grid.ofRows
private theorem box17503_1_gram159_right_eq : splitChild? row17503Orientation.signs box17503_1_gram159_run0 0 0 1 10 (52528307726316) true = box17503_1_gram159_right := by decide +kernel

private def box17503_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram159_left.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187a984918487a375a184a1a381a081a041))).map Grid.toRows)
private def box17503_1_gram160_run0 : Option (Grid 11) := box17503_1_gram160_run0Rows.map Grid.ofRows
private theorem box17503_1_gram160_run0_eq : (box17503_1_gram159_left.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187a984918487a375a184a1a381a081a041)) = box17503_1_gram160_run0 := by decide +kernel

private def box17503_1_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram160_run0.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187))).map Grid.toRows)
private def box17503_1_gram160_run8 : Option (Grid 11) := box17503_1_gram160_run8Rows.map Grid.ofRows
private theorem box17503_1_gram160_run8_eq : (box17503_1_gram160_run0.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187)) = box17503_1_gram160_run8 := by decide +kernel

private def box17503_1_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram160_run8.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a1))).map Grid.toRows)
private def box17503_1_gram160_run16 : Option (Grid 11) := box17503_1_gram160_run16Rows.map Grid.ofRows
private theorem box17503_1_gram160_run16_eq : (box17503_1_gram160_run8.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a1)) = box17503_1_gram160_run16 := by decide +kernel

private def box17503_1_gram160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram160_run16.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276))).map Grid.toRows)
private def box17503_1_gram160_run24 : Option (Grid 11) := box17503_1_gram160_run24Rows.map Grid.ofRows
private theorem box17503_1_gram160_run24_eq : (box17503_1_gram160_run16.bind (run row17503Orientation.signs 8 0x92769243976292a172a142a19781a251425121a042985187a0879276)) = box17503_1_gram160_run24 := by decide +kernel

private def box17503_1_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram160_run24.bind (run row17503Orientation.signs 6 0x92769243976292a172a142a1))).map Grid.toRows)
private def box17503_1_gram160_run32 : Option (Grid 11) := box17503_1_gram160_run32Rows.map Grid.ofRows
private theorem box17503_1_gram160_run32_eq : (box17503_1_gram160_run24.bind (run row17503Orientation.signs 6 0x92769243976292a172a142a1)) = box17503_1_gram160_run32 := by decide +kernel

private theorem box17503_1_gram160_run : box17503_1_gram159_left.bind (run row17503Orientation.signs 38 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187a984918487a375a184a1a381a081a041) = box17503_1_gram160_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187a984918487a375a184a1a381a081a041 box17503_1_gram160_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187 box17503_1_gram160_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a1 box17503_1_gram160_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x92769243976292a172a142a19781a251425121a042985187a0879276 box17503_1_gram160_run24_eq (box17503_1_gram160_run32_eq))))

def box17503_1_gram160 : Tree 11 := .close 38 0x92769243976292a172a142a19781a251425121a042985187a0879276a28597a471a49384708387a175a174a154a182a172a174814381a25151a85187a984918487a375a184a1a381a081a041
private theorem box17503_1_gram160_checked : box17503_1_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram160_run (by decide +kernel)

private def box17503_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram159_right.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_1_gram161_run0 : Option (Grid 11) := box17503_1_gram161_run0Rows.map Grid.ofRows
private theorem box17503_1_gram161_run0_eq : (box17503_1_gram159_right.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_1_gram161_run0 := by decide +kernel

private theorem box17503_1_gram161_run : box17503_1_gram159_right.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_1_gram161_run0 :=
  box17503_1_gram161_run0_eq

private def box17503_1_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram161_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram161_left : Option (Grid 11) := box17503_1_gram161_leftRows.map Grid.ofRows
private theorem box17503_1_gram161_left_eq : splitChild? row17503Orientation.signs box17503_1_gram161_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram161_left := by decide +kernel

private def box17503_1_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram161_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram161_right : Option (Grid 11) := box17503_1_gram161_rightRows.map Grid.ofRows
private theorem box17503_1_gram161_right_eq : splitChild? row17503Orientation.signs box17503_1_gram161_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram161_right := by decide +kernel

private def box17503_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram161_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a97474a172a197817481a25151a850a85187918487a184a1a081))).map Grid.toRows)
private def box17503_1_gram162_run0 : Option (Grid 11) := box17503_1_gram162_run0Rows.map Grid.ofRows
private theorem box17503_1_gram162_run0_eq : (box17503_1_gram161_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a97474a172a197817481a25151a850a85187918487a184a1a081)) = box17503_1_gram162_run0 := by decide +kernel

private def box17503_1_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram162_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a97474a172a197817481))).map Grid.toRows)
private def box17503_1_gram162_run8 : Option (Grid 11) := box17503_1_gram162_run8Rows.map Grid.ofRows
private theorem box17503_1_gram162_run8_eq : (box17503_1_gram162_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a97474a172a197817481)) = box17503_1_gram162_run8 := by decide +kernel

private def box17503_1_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram162_run8.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_1_gram162_run16 : Option (Grid 11) := box17503_1_gram162_run16Rows.map Grid.ofRows
private theorem box17503_1_gram162_run16_eq : (box17503_1_gram162_run8.bind (run row17503Orientation.signs 1 0x8051)) = box17503_1_gram162_run16 := by decide +kernel

private theorem box17503_1_gram162_run : box17503_1_gram161_left.bind (run row17503Orientation.signs 17 0x8051512021a99276a97474a172a197817481a25151a850a85187918487a184a1a081) = box17503_1_gram162_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8051512021a99276a97474a172a197817481a25151a850a85187918487a184a1a081 box17503_1_gram162_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a99276a97474a172a197817481 box17503_1_gram162_run8_eq (box17503_1_gram162_run16_eq))

def box17503_1_gram162 : Tree 11 := .close 17 0x8051512021a99276a97474a172a197817481a25151a850a85187918487a184a1a081
private theorem box17503_1_gram162_checked : box17503_1_gram162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram161_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram162_run (by decide +kernel)

private def box17503_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram161_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a184a1))).map Grid.toRows)
private def box17503_1_gram163_run0 : Option (Grid 11) := box17503_1_gram163_run0Rows.map Grid.ofRows
private theorem box17503_1_gram163_run0_eq : (box17503_1_gram161_right.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a184a1)) = box17503_1_gram163_run0 := by decide +kernel

private def box17503_1_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram163_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481))).map Grid.toRows)
private def box17503_1_gram163_run8 : Option (Grid 11) := box17503_1_gram163_run8Rows.map Grid.ofRows
private theorem box17503_1_gram163_run8_eq : (box17503_1_gram163_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a97474a172a197817481)) = box17503_1_gram163_run8 := by decide +kernel

private theorem box17503_1_gram163_run : box17503_1_gram161_right.bind (run row17503Orientation.signs 16 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a184a1) = box17503_1_gram163_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a184a1 box17503_1_gram163_run0_eq (box17503_1_gram163_run8_eq)

def box17503_1_gram163 : Tree 11 := .close 16 0xa21021a99276a97474a172a197817481a25151a85187a0879184708387a184a1
private theorem box17503_1_gram163_checked : box17503_1_gram163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram161_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram163_run (by decide +kernel)

def box17503_1_gram161 : Tree 11 := .split 2 0x87a3a381 8 10 (-130282393000512) box17503_1_gram162 box17503_1_gram163
private theorem box17503_1_gram161_checked : box17503_1_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram159_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram161_run box17503_1_gram161_left_eq box17503_1_gram161_right_eq box17503_1_gram162_checked box17503_1_gram163_checked

def box17503_1_gram159 : Tree 11 := .split 7 0xa0414031438175a8518384a18031 1 10 (52528307726316) box17503_1_gram160 box17503_1_gram161
private theorem box17503_1_gram159_checked : box17503_1_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram158_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram159_run box17503_1_gram159_left_eq box17503_1_gram159_right_eq box17503_1_gram160_checked box17503_1_gram161_checked

private def box17503_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram158_right.bind (run row17503Orientation.signs 4 0xa341438184318031))).map Grid.toRows)
private def box17503_1_gram164_run0 : Option (Grid 11) := box17503_1_gram164_run0Rows.map Grid.ofRows
private theorem box17503_1_gram164_run0_eq : (box17503_1_gram158_right.bind (run row17503Orientation.signs 4 0xa341438184318031)) = box17503_1_gram164_run0 := by decide +kernel

private theorem box17503_1_gram164_run : box17503_1_gram158_right.bind (run row17503Orientation.signs 4 0xa341438184318031) = box17503_1_gram164_run0 :=
  box17503_1_gram164_run0_eq

private def box17503_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram164_run0 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram164_left : Option (Grid 11) := box17503_1_gram164_leftRows.map Grid.ofRows
private theorem box17503_1_gram164_left_eq : splitChild? row17503Orientation.signs box17503_1_gram164_run0 0 0 1 10 (52528307726316) false = box17503_1_gram164_left := by decide +kernel

private def box17503_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram164_run0 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram164_right : Option (Grid 11) := box17503_1_gram164_rightRows.map Grid.ofRows
private theorem box17503_1_gram164_right_eq : splitChild? row17503Orientation.signs box17503_1_gram164_run0 0 0 1 10 (52528307726316) true = box17503_1_gram164_right := by decide +kernel

private def box17503_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram164_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_1_gram165_run0 : Option (Grid 11) := box17503_1_gram165_run0Rows.map Grid.ofRows
private theorem box17503_1_gram165_run0_eq : (box17503_1_gram164_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_1_gram165_run0 := by decide +kernel

private theorem box17503_1_gram165_run : box17503_1_gram164_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_1_gram165_run0 :=
  box17503_1_gram165_run0_eq

private def box17503_1_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram165_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram165_left : Option (Grid 11) := box17503_1_gram165_leftRows.map Grid.ofRows
private theorem box17503_1_gram165_left_eq : splitChild? row17503Orientation.signs box17503_1_gram165_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram165_left := by decide +kernel

private def box17503_1_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram165_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram165_right : Option (Grid 11) := box17503_1_gram165_rightRows.map Grid.ofRows
private theorem box17503_1_gram165_right_eq : splitChild? row17503Orientation.signs box17503_1_gram165_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram165_right := by decide +kernel

private def box17503_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram165_left.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a154a1a941512051a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram166_run0 : Option (Grid 11) := box17503_1_gram166_run0Rows.map Grid.ofRows
private theorem box17503_1_gram166_run0_eq : (box17503_1_gram165_left.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a154a1a941512051a850a8918484a1a081)) = box17503_1_gram166_run0 := by decide +kernel

private def box17503_1_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram166_run0.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a1))).map Grid.toRows)
private def box17503_1_gram166_run8 : Option (Grid 11) := box17503_1_gram166_run8Rows.map Grid.ofRows
private theorem box17503_1_gram166_run8_eq : (box17503_1_gram166_run0.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a1)) = box17503_1_gram166_run8 := by decide +kernel

private def box17503_1_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram166_run8.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a09276))).map Grid.toRows)
private def box17503_1_gram166_run16 : Option (Grid 11) := box17503_1_gram166_run16Rows.map Grid.ofRows
private theorem box17503_1_gram166_run16_eq : (box17503_1_gram166_run8.bind (run row17503Orientation.signs 8 0x21a7a297219772969276976297a192a1a251725121a09276)) = box17503_1_gram166_run16 := by decide +kernel

private def box17503_1_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram166_run16.bind (run row17503Orientation.signs 4 0x21a7a29721977296))).map Grid.toRows)
private def box17503_1_gram166_run24 : Option (Grid 11) := box17503_1_gram166_run24Rows.map Grid.ofRows
private theorem box17503_1_gram166_run24_eq : (box17503_1_gram166_run16.bind (run row17503Orientation.signs 4 0x21a7a29721977296)) = box17503_1_gram166_run24 := by decide +kernel

private theorem box17503_1_gram166_run : box17503_1_gram165_left.bind (run row17503Orientation.signs 28 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a154a1a941512051a850a8918484a1a081) = box17503_1_gram166_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a154a1a941512051a850a8918484a1a081 box17503_1_gram166_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a1 box17503_1_gram166_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7a297219772969276976297a192a1a251725121a09276 box17503_1_gram166_run16_eq (box17503_1_gram166_run24_eq)))

def box17503_1_gram166 : Tree 11 := .close 28 0x21a7a297219772969276976297a192a1a251725121a0927697a475a174a172a17451a25151a875a154a1a941512051a850a8918484a1a081
private theorem box17503_1_gram166_checked : box17503_1_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram165_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram166_run (by decide +kernel)

private def box17503_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram165_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381512053a851a850a887a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram167_run0 : Option (Grid 11) := box17503_1_gram167_run0Rows.map Grid.ofRows
private theorem box17503_1_gram167_run0_eq : (box17503_1_gram165_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381512053a851a850a887a384a1a381a081)) = box17503_1_gram167_run0 := by decide +kernel

private def box17503_1_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram167_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381))).map Grid.toRows)
private def box17503_1_gram167_run8 : Option (Grid 11) := box17503_1_gram167_run8Rows.map Grid.ofRows
private theorem box17503_1_gram167_run8_eq : (box17503_1_gram167_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381)) = box17503_1_gram167_run8 := by decide +kernel

private def box17503_1_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram167_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a1))).map Grid.toRows)
private def box17503_1_gram167_run16 : Option (Grid 11) := box17503_1_gram167_run16Rows.map Grid.ofRows
private theorem box17503_1_gram167_run16_eq : (box17503_1_gram167_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a1)) = box17503_1_gram167_run16 := by decide +kernel

private def box17503_1_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram167_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942985087))).map Grid.toRows)
private def box17503_1_gram167_run24 : Option (Grid 11) := box17503_1_gram167_run24Rows.map Grid.ofRows
private theorem box17503_1_gram167_run24_eq : (box17503_1_gram167_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942985087)) = box17503_1_gram167_run24 := by decide +kernel

private def box17503_1_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram167_run24.bind (run row17503Orientation.signs 3 0x439292a142a1))).map Grid.toRows)
private def box17503_1_gram167_run32 : Option (Grid 11) := box17503_1_gram167_run32Rows.map Grid.ofRows
private theorem box17503_1_gram167_run32_eq : (box17503_1_gram167_run24.bind (run row17503Orientation.signs 3 0x439292a142a1)) = box17503_1_gram167_run32 := by decide +kernel

private theorem box17503_1_gram167_run : box17503_1_gram165_right.bind (run row17503Orientation.signs 35 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381512053a851a850a887a384a1a381a081) = box17503_1_gram167_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381512053a851a850a887a384a1a381a081 box17503_1_gram167_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381 box17503_1_gram167_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a1 box17503_1_gram167_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x439292a142a1a251425121a05120321021a942985087 box17503_1_gram167_run24_eq (box17503_1_gram167_run32_eq))))

def box17503_1_gram167 : Tree 11 := .close 35 0x439292a142a1a251425121a05120321021a9429850879276a98597a4954375a174a154a172a17481a25151a85187938487a175a14381512053a851a850a887a384a1a381a081
private theorem box17503_1_gram167_checked : box17503_1_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram165_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram167_run (by decide +kernel)

def box17503_1_gram165 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-130282393000512) box17503_1_gram166 box17503_1_gram167
private theorem box17503_1_gram165_checked : box17503_1_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram165_run box17503_1_gram165_left_eq box17503_1_gram165_right_eq box17503_1_gram166_checked box17503_1_gram167_checked

private def box17503_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram164_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081))).map Grid.toRows)
private def box17503_1_gram168_run0 : Option (Grid 11) := box17503_1_gram168_run0Rows.map Grid.ofRows
private theorem box17503_1_gram168_run0_eq : (box17503_1_gram164_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081)) = box17503_1_gram168_run0 := by decide +kernel

private theorem box17503_1_gram168_run : box17503_1_gram164_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081) = box17503_1_gram168_run0 :=
  box17503_1_gram168_run0_eq

private def box17503_1_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram168_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram168_left : Option (Grid 11) := box17503_1_gram168_leftRows.map Grid.ofRows
private theorem box17503_1_gram168_left_eq : splitChild? row17503Orientation.signs box17503_1_gram168_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram168_left := by decide +kernel

private def box17503_1_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram168_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram168_right : Option (Grid 11) := box17503_1_gram168_rightRows.map Grid.ofRows
private theorem box17503_1_gram168_right_eq : splitChild? row17503Orientation.signs box17503_1_gram168_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram168_right := by decide +kernel

private def box17503_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram168_left.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a0512053a891a851a850a8a28584a140a1a081))).map Grid.toRows)
private def box17503_1_gram169_run0 : Option (Grid 11) := box17503_1_gram169_run0Rows.map Grid.ofRows
private theorem box17503_1_gram169_run0_eq : (box17503_1_gram168_left.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a0512053a891a851a850a8a28584a140a1a081)) = box17503_1_gram169_run0 := by decide +kernel

private def box17503_1_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a05120))).map Grid.toRows)
private def box17503_1_gram169_run8 : Option (Grid 11) := box17503_1_gram169_run8Rows.map Grid.ofRows
private theorem box17503_1_gram169_run8_eq : (box17503_1_gram169_run0.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a05120)) = box17503_1_gram169_run8 := by decide +kernel

private def box17503_1_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run8.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a47453))).map Grid.toRows)
private def box17503_1_gram169_run16 : Option (Grid 11) := box17503_1_gram169_run16Rows.map Grid.ofRows
private theorem box17503_1_gram169_run16_eq : (box17503_1_gram169_run8.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a47453)) = box17503_1_gram169_run16 := by decide +kernel

private def box17503_1_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run16.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a7))).map Grid.toRows)
private def box17503_1_gram169_run24 : Option (Grid 11) := box17503_1_gram169_run24Rows.map Grid.ofRows
private theorem box17503_1_gram169_run24_eq : (box17503_1_gram169_run16.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a7)) = box17503_1_gram169_run24 := by decide +kernel

private def box17503_1_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run24.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974))).map Grid.toRows)
private def box17503_1_gram169_run32 : Option (Grid 11) := box17503_1_gram169_run32Rows.map Grid.ofRows
private theorem box17503_1_gram169_run32_eq : (box17503_1_gram169_run24.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974)) = box17503_1_gram169_run32 := by decide +kernel

private def box17503_1_gram169_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run32.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a1))).map Grid.toRows)
private def box17503_1_gram169_run40 : Option (Grid 11) := box17503_1_gram169_run40Rows.map Grid.ofRows
private theorem box17503_1_gram169_run40_eq : (box17503_1_gram169_run32.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a1)) = box17503_1_gram169_run40 := by decide +kernel

private def box17503_1_gram169_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run40.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a671))).map Grid.toRows)
private def box17503_1_gram169_run48 : Option (Grid 11) := box17503_1_gram169_run48Rows.map Grid.ofRows
private theorem box17503_1_gram169_run48_eq : (box17503_1_gram169_run40.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a671)) = box17503_1_gram169_run48 := by decide +kernel

private def box17503_1_gram169_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run48.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8))).map Grid.toRows)
private def box17503_1_gram169_run56 : Option (Grid 11) := box17503_1_gram169_run56Rows.map Grid.ofRows
private theorem box17503_1_gram169_run56_eq : (box17503_1_gram169_run48.bind (run row17503Orientation.signs 8 0xa92191a021a0a960a160a250a610a21061a950a8)) = box17503_1_gram169_run56 := by decide +kernel

private def box17503_1_gram169_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram169_run56.bind (run row17503Orientation.signs 2 0xa92191a0))).map Grid.toRows)
private def box17503_1_gram169_run64 : Option (Grid 11) := box17503_1_gram169_run64Rows.map Grid.ofRows
private theorem box17503_1_gram169_run64_eq : (box17503_1_gram169_run56.bind (run row17503Orientation.signs 2 0xa92191a0)) = box17503_1_gram169_run64 := by decide +kernel

private theorem box17503_1_gram169_run : box17503_1_gram168_left.bind (run row17503Orientation.signs 66 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a0512053a891a851a850a8a28584a140a1a081) = box17503_1_gram169_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a0512053a891a851a850a8a28584a140a1a081 box17503_1_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a05120 box17503_1_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a47453 box17503_1_gram169_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a7 box17503_1_gram169_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974 box17503_1_gram169_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a1 box17503_1_gram169_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a671 box17503_1_gram169_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191a021a0a960a160a250a610a21061a950a8 box17503_1_gram169_run56_eq (box17503_1_gram169_run64_eq))))))))

def box17503_1_gram169 : Tree 11 := .close 66 0xa92191a021a0a960a160a250a610a21061a950a8a096619490625062605290a160a1a67165716480612092766194a974605297a16571648061206052657161206194a974605297a175a174a121a0512050a864a771a4a97474a172a1a041403171a4745397a175a154a14381a941904121a0512053a891a851a850a8a28584a140a1a081
private theorem box17503_1_gram169_checked : box17503_1_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram168_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram169_run (by decide +kernel)

private def box17503_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram168_right.bind (run row17503Orientation.signs 2 0x512050a8))).map Grid.toRows)
private def box17503_1_gram170_run0 : Option (Grid 11) := box17503_1_gram170_run0Rows.map Grid.ofRows
private theorem box17503_1_gram170_run0_eq : (box17503_1_gram168_right.bind (run row17503Orientation.signs 2 0x512050a8)) = box17503_1_gram170_run0 := by decide +kernel

private theorem box17503_1_gram170_run : box17503_1_gram168_right.bind (run row17503Orientation.signs 2 0x512050a8) = box17503_1_gram170_run0 :=
  box17503_1_gram170_run0_eq

private def box17503_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram170_run0 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram170_left : Option (Grid 11) := box17503_1_gram170_leftRows.map Grid.ofRows
private theorem box17503_1_gram170_left_eq : splitChild? row17503Orientation.signs box17503_1_gram170_run0 0 0 1 8 (182548527105476) false = box17503_1_gram170_left := by decide +kernel

private def box17503_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram170_run0 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram170_right : Option (Grid 11) := box17503_1_gram170_rightRows.map Grid.ofRows
private theorem box17503_1_gram170_right_eq : splitChild? row17503Orientation.signs box17503_1_gram170_run0 0 0 1 8 (182548527105476) true = box17503_1_gram170_right := by decide +kernel

private def box17503_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram170_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram171_run0 : Option (Grid 11) := box17503_1_gram171_run0Rows.map Grid.ofRows
private theorem box17503_1_gram171_run0_eq : (box17503_1_gram170_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a941215051a850a8918484a1a081)) = box17503_1_gram171_run0 := by decide +kernel

private def box17503_1_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram171_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_1_gram171_run8 : Option (Grid 11) := box17503_1_gram171_run8Rows.map Grid.ofRows
private theorem box17503_1_gram171_run8_eq : (box17503_1_gram171_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_1_gram171_run8 := by decide +kernel

private theorem box17503_1_gram171_run : box17503_1_gram170_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a251a941215051a850a8918484a1a081) = box17503_1_gram171_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a251a941215051a850a8918484a1a081 box17503_1_gram171_run0_eq (box17503_1_gram171_run8_eq)

def box17503_1_gram171 : Tree 11 := .close 12 0x927697a192a172a1a251a941215051a850a8918484a1a081
private theorem box17503_1_gram171_checked : box17503_1_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram170_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram171_run (by decide +kernel)

private def box17503_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram170_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a251a94121a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_1_gram172_run0 : Option (Grid 11) := box17503_1_gram172_run0Rows.map Grid.ofRows
private theorem box17503_1_gram172_run0_eq : (box17503_1_gram170_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a251a94121a051a8918484a1a0818031)) = box17503_1_gram172_run0 := by decide +kernel

private def box17503_1_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram172_run0.bind (run row17503Orientation.signs 4 0x21a7729697a192a1))).map Grid.toRows)
private def box17503_1_gram172_run8 : Option (Grid 11) := box17503_1_gram172_run8Rows.map Grid.ofRows
private theorem box17503_1_gram172_run8_eq : (box17503_1_gram172_run0.bind (run row17503Orientation.signs 4 0x21a7729697a192a1)) = box17503_1_gram172_run8 := by decide +kernel

private theorem box17503_1_gram172_run : box17503_1_gram170_right.bind (run row17503Orientation.signs 12 0x21a7729697a192a1a251a94121a051a8918484a1a0818031) = box17503_1_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21a7729697a192a1a251a94121a051a8918484a1a0818031 box17503_1_gram172_run0_eq (box17503_1_gram172_run8_eq)

def box17503_1_gram172 : Tree 11 := .close 12 0x21a7729697a192a1a251a94121a051a8918484a1a0818031
private theorem box17503_1_gram172_checked : box17503_1_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram172_run (by decide +kernel)

def box17503_1_gram170 : Tree 11 := .split 2 0x512050a8 1 8 (182548527105476) box17503_1_gram171 box17503_1_gram172
private theorem box17503_1_gram170_checked : box17503_1_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram168_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram170_run box17503_1_gram170_left_eq box17503_1_gram170_right_eq box17503_1_gram171_checked box17503_1_gram172_checked

def box17503_1_gram168 : Tree 11 := .split 5 0xa0414031438184a1a081 8 10 (-130282393000512) box17503_1_gram169 box17503_1_gram170
private theorem box17503_1_gram168_checked : box17503_1_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram164_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram168_run box17503_1_gram168_left_eq box17503_1_gram168_right_eq box17503_1_gram169_checked box17503_1_gram170_checked

def box17503_1_gram164 : Tree 11 := .split 4 0xa341438184318031 1 10 (52528307726316) box17503_1_gram165 box17503_1_gram168
private theorem box17503_1_gram164_checked : box17503_1_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram158_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram164_run box17503_1_gram164_left_eq box17503_1_gram164_right_eq box17503_1_gram165_checked box17503_1_gram168_checked

def box17503_1_gram158 : Tree 11 := .split 3 0x53a882a5a285 1 8 (170019590148610) box17503_1_gram159 box17503_1_gram164
private theorem box17503_1_gram158_checked : box17503_1_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram157_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram158_run box17503_1_gram158_left_eq box17503_1_gram158_right_eq box17503_1_gram159_checked box17503_1_gram164_checked

private def box17503_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram157_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_1_gram173_run0 : Option (Grid 11) := box17503_1_gram173_run0Rows.map Grid.ofRows
private theorem box17503_1_gram173_run0_eq : (box17503_1_gram157_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_1_gram173_run0 := by decide +kernel

private theorem box17503_1_gram173_run : box17503_1_gram157_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_1_gram173_run0 :=
  box17503_1_gram173_run0_eq

private def box17503_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram173_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram173_left : Option (Grid 11) := box17503_1_gram173_leftRows.map Grid.ofRows
private theorem box17503_1_gram173_left_eq : splitChild? row17503Orientation.signs box17503_1_gram173_run0 0 0 1 8 (170019590148610) false = box17503_1_gram173_left := by decide +kernel

private def box17503_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram173_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram173_right : Option (Grid 11) := box17503_1_gram173_rightRows.map Grid.ofRows
private theorem box17503_1_gram173_right_eq : splitChild? row17503Orientation.signs box17503_1_gram173_run0 0 0 1 8 (170019590148610) true = box17503_1_gram173_right := by decide +kernel

private def box17503_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram173_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a174a197817481a251725175a8518787a175a887a39183a381))).map Grid.toRows)
private def box17503_1_gram174_run0 : Option (Grid 11) := box17503_1_gram174_run0Rows.map Grid.ofRows
private theorem box17503_1_gram174_run0_eq : (box17503_1_gram173_left.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a174a197817481a251725175a8518787a175a887a39183a381)) = box17503_1_gram174_run0 := by decide +kernel

private def box17503_1_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram174_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a174a197817481a251))).map Grid.toRows)
private def box17503_1_gram174_run8 : Option (Grid 11) := box17503_1_gram174_run8Rows.map Grid.ofRows
private theorem box17503_1_gram174_run8_eq : (box17503_1_gram174_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a97475a174a197817481a251)) = box17503_1_gram174_run8 := by decide +kernel

private def box17503_1_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram174_run8.bind (run row17503Orientation.signs 3 0x512021a95187))).map Grid.toRows)
private def box17503_1_gram174_run16 : Option (Grid 11) := box17503_1_gram174_run16Rows.map Grid.ofRows
private theorem box17503_1_gram174_run16_eq : (box17503_1_gram174_run8.bind (run row17503Orientation.signs 3 0x512021a95187)) = box17503_1_gram174_run16 := by decide +kernel

private theorem box17503_1_gram174_run : box17503_1_gram173_left.bind (run row17503Orientation.signs 19 0x512021a9518750879276a97475a174a197817481a251725175a8518787a175a887a39183a381) = box17503_1_gram174_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x512021a9518750879276a97475a174a197817481a251725175a8518787a175a887a39183a381 box17503_1_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a9518750879276a97475a174a197817481a251 box17503_1_gram174_run8_eq (box17503_1_gram174_run16_eq))

def box17503_1_gram174 : Tree 11 := .close 19 0x512021a9518750879276a97475a174a197817481a251725175a8518787a175a887a39183a381
private theorem box17503_1_gram174_checked : box17503_1_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram174_run (by decide +kernel)

private def box17503_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram173_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031))).map Grid.toRows)
private def box17503_1_gram175_run0 : Option (Grid 11) := box17503_1_gram175_run0Rows.map Grid.ofRows
private theorem box17503_1_gram175_run0_eq : (box17503_1_gram173_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031)) = box17503_1_gram175_run0 := by decide +kernel

private theorem box17503_1_gram175_run : box17503_1_gram173_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031) = box17503_1_gram175_run0 :=
  box17503_1_gram175_run0_eq

private def box17503_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram175_run0 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram175_left : Option (Grid 11) := box17503_1_gram175_leftRows.map Grid.ofRows
private theorem box17503_1_gram175_left_eq : splitChild? row17503Orientation.signs box17503_1_gram175_run0 0 0 1 10 (52528307726316) false = box17503_1_gram175_left := by decide +kernel

private def box17503_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram175_run0 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram175_right : Option (Grid 11) := box17503_1_gram175_rightRows.map Grid.ofRows
private theorem box17503_1_gram175_right_eq : splitChild? row17503Orientation.signs box17503_1_gram175_run0 0 0 1 10 (52528307726316) true = box17503_1_gram175_right := by decide +kernel

private def box17503_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram175_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a25151a85187938487a375a184a1a381a041))).map Grid.toRows)
private def box17503_1_gram176_run0 : Option (Grid 11) := box17503_1_gram176_run0Rows.map Grid.ofRows
private theorem box17503_1_gram176_run0_eq : (box17503_1_gram175_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a25151a85187938487a375a184a1a381a041)) = box17503_1_gram176_run0 := by decide +kernel

private def box17503_1_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram176_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a251))).map Grid.toRows)
private def box17503_1_gram176_run8 : Option (Grid 11) := box17503_1_gram176_run8Rows.map Grid.ofRows
private theorem box17503_1_gram176_run8_eq : (box17503_1_gram176_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a251)) = box17503_1_gram176_run8 := by decide +kernel

private def box17503_1_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram176_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a087))).map Grid.toRows)
private def box17503_1_gram176_run16 : Option (Grid 11) := box17503_1_gram176_run16Rows.map Grid.ofRows
private theorem box17503_1_gram176_run16_eq : (box17503_1_gram176_run8.bind (run row17503Orientation.signs 8 0xa21021a9927697a4a97474a197817451a251725121a05187a087)) = box17503_1_gram176_run16 := by decide +kernel

private def box17503_1_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram176_run16.bind (run row17503Orientation.signs 5 0xa21021a9927697a4a974))).map Grid.toRows)
private def box17503_1_gram176_run24 : Option (Grid 11) := box17503_1_gram176_run24Rows.map Grid.ofRows
private theorem box17503_1_gram176_run24_eq : (box17503_1_gram176_run16.bind (run row17503Orientation.signs 5 0xa21021a9927697a4a974)) = box17503_1_gram176_run24 := by decide +kernel

private theorem box17503_1_gram176_run : box17503_1_gram175_left.bind (run row17503Orientation.signs 29 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a25151a85187938487a375a184a1a381a041) = box17503_1_gram176_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a25151a85187938487a375a184a1a381a041 box17503_1_gram176_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a251 box17503_1_gram176_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9927697a4a97474a197817451a251725121a05187a087 box17503_1_gram176_run16_eq (box17503_1_gram176_run24_eq)))

def box17503_1_gram176 : Tree 11 := .close 29 0xa21021a9927697a4a97474a197817451a251725121a05187a08771a49183708387a175a154a17481a25151a85187938487a375a184a1a381a041
private theorem box17503_1_gram176_checked : box17503_1_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram175_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram176_run (by decide +kernel)

private def box17503_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram175_right.bind (run row17503Orientation.signs 7 0x75a1a0414031438151a851a484a1))).map Grid.toRows)
private def box17503_1_gram177_run0 : Option (Grid 11) := box17503_1_gram177_run0Rows.map Grid.ofRows
private theorem box17503_1_gram177_run0_eq : (box17503_1_gram175_right.bind (run row17503Orientation.signs 7 0x75a1a0414031438151a851a484a1)) = box17503_1_gram177_run0 := by decide +kernel

private theorem box17503_1_gram177_run : box17503_1_gram175_right.bind (run row17503Orientation.signs 7 0x75a1a0414031438151a851a484a1) = box17503_1_gram177_run0 :=
  box17503_1_gram177_run0_eq

private def box17503_1_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram177_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram177_left : Option (Grid 11) := box17503_1_gram177_leftRows.map Grid.ofRows
private theorem box17503_1_gram177_left_eq : splitChild? row17503Orientation.signs box17503_1_gram177_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram177_left := by decide +kernel

private def box17503_1_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram177_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram177_right : Option (Grid 11) := box17503_1_gram177_rightRows.map Grid.ofRows
private theorem box17503_1_gram177_right_eq : splitChild? row17503Orientation.signs box17503_1_gram177_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram177_right := by decide +kernel

private def box17503_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram177_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a174a1745151a854a1512050a8a381a081))).map Grid.toRows)
private def box17503_1_gram178_run0 : Option (Grid 11) := box17503_1_gram178_run0Rows.map Grid.ofRows
private theorem box17503_1_gram178_run0_eq : (box17503_1_gram177_left.bind (run row17503Orientation.signs 8 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a174a1745151a854a1512050a8a381a081)) = box17503_1_gram178_run0 := by decide +kernel

private def box17503_1_gram178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram178_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a1))).map Grid.toRows)
private def box17503_1_gram178_run8 : Option (Grid 11) := box17503_1_gram178_run8Rows.map Grid.ofRows
private theorem box17503_1_gram178_run8_eq : (box17503_1_gram178_run0.bind (run row17503Orientation.signs 8 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a1)) = box17503_1_gram178_run8 := by decide +kernel

private def box17503_1_gram178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram178_run8.bind (run row17503Orientation.signs 6 0x512021a950a8927697a4a974))).map Grid.toRows)
private def box17503_1_gram178_run16 : Option (Grid 11) := box17503_1_gram178_run16Rows.map Grid.ofRows
private theorem box17503_1_gram178_run16_eq : (box17503_1_gram178_run8.bind (run row17503Orientation.signs 6 0x512021a950a8927697a4a974)) = box17503_1_gram178_run16 := by decide +kernel

private theorem box17503_1_gram178_run : box17503_1_gram177_left.bind (run row17503Orientation.signs 22 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a174a1745151a854a1512050a8a381a081) = box17503_1_gram178_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a174a1745151a854a1512050a8a381a081 box17503_1_gram178_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a1 box17503_1_gram178_run8_eq (box17503_1_gram178_run16_eq))

def box17503_1_gram178 : Tree 11 := .close 22 0x512021a950a8927697a4a974a08374a1a371a251725197a471a475a174a1745151a854a1512050a8a381a081
private theorem box17503_1_gram178_checked : box17503_1_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram177_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram178_run (by decide +kernel)

private def box17503_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram177_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a85187a9849384918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram179_run0 : Option (Grid 11) := box17503_1_gram179_run0Rows.map Grid.ofRows
private theorem box17503_1_gram179_run0_eq : (box17503_1_gram177_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a85187a9849384918487a384a1a381a081)) = box17503_1_gram179_run0 := by decide +kernel

private def box17503_1_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram179_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a8))).map Grid.toRows)
private def box17503_1_gram179_run8 : Option (Grid 11) := box17503_1_gram179_run8Rows.map Grid.ofRows
private theorem box17503_1_gram179_run8_eq : (box17503_1_gram179_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a8)) = box17503_1_gram179_run8 := by decide +kernel

private def box17503_1_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram179_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a0874296927697859543))).map Grid.toRows)
private def box17503_1_gram179_run16 : Option (Grid 11) := box17503_1_gram179_run16Rows.map Grid.ofRows
private theorem box17503_1_gram179_run16_eq : (box17503_1_gram179_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121a05187a0874296927697859543)) = box17503_1_gram179_run16 := by decide +kernel

private def box17503_1_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram179_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a2514251))).map Grid.toRows)
private def box17503_1_gram179_run24 : Option (Grid 11) := box17503_1_gram179_run24Rows.map Grid.ofRows
private theorem box17503_1_gram179_run24_eq : (box17503_1_gram179_run16.bind (run row17503Orientation.signs 5 0xa94292a142a1a2514251)) = box17503_1_gram179_run24 := by decide +kernel

private theorem box17503_1_gram179_run : box17503_1_gram177_right.bind (run row17503Orientation.signs 29 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a85187a9849384918487a384a1a381a081) = box17503_1_gram179_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a85187a9849384918487a384a1a381a081 box17503_1_gram179_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a8 box17503_1_gram179_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a142a1a2514251a92121a05187a0874296927697859543 box17503_1_gram179_run16_eq (box17503_1_gram179_run24_eq)))

def box17503_1_gram179 : Tree 11 := .close 29 0xa94292a142a1a2514251a92121a05187a087429692769785954387a175a154a172a14381a25153a851a85187a9849384918487a384a1a381a081
private theorem box17503_1_gram179_checked : box17503_1_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram177_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram179_run (by decide +kernel)

def box17503_1_gram177 : Tree 11 := .split 7 0x75a1a0414031438151a851a484a1 8 10 (-104364364575780) box17503_1_gram178 box17503_1_gram179
private theorem box17503_1_gram177_checked : box17503_1_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram175_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram177_run box17503_1_gram177_left_eq box17503_1_gram177_right_eq box17503_1_gram178_checked box17503_1_gram179_checked

def box17503_1_gram175 : Tree 11 := .split 8 0x40315183438153a884a1a38184318031 1 10 (52528307726316) box17503_1_gram176 box17503_1_gram177
private theorem box17503_1_gram175_checked : box17503_1_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram173_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram175_run box17503_1_gram175_left_eq box17503_1_gram175_right_eq box17503_1_gram176_checked box17503_1_gram177_checked

def box17503_1_gram173 : Tree 11 := .split 1 0x75a8 1 8 (170019590148610) box17503_1_gram174 box17503_1_gram175
private theorem box17503_1_gram173_checked : box17503_1_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram157_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram173_run box17503_1_gram173_left_eq box17503_1_gram173_right_eq box17503_1_gram174_checked box17503_1_gram175_checked

def box17503_1_gram157 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram158 box17503_1_gram173
theorem box17503_1_gram157_checked : box17503_1_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram156_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram157_run box17503_1_gram157_left_eq box17503_1_gram157_right_eq box17503_1_gram158_checked box17503_1_gram173_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
