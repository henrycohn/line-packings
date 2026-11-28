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
private def box17503_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram156_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
private def box17503_1_gram180_run0 : Option (Grid 11) := box17503_1_gram180_run0Rows.map Grid.ofRows
private theorem box17503_1_gram180_run0_eq : (box17503_1_gram156_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_1_gram180_run0 := by decide +kernel

private theorem box17503_1_gram180_run : box17503_1_gram156_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_1_gram180_run0 :=
  box17503_1_gram180_run0_eq

private def box17503_1_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram180_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram180_left : Option (Grid 11) := box17503_1_gram180_leftRows.map Grid.ofRows
private theorem box17503_1_gram180_left_eq : splitChild? row17503Orientation.signs box17503_1_gram180_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram180_left := by decide +kernel

private def box17503_1_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram180_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram180_right : Option (Grid 11) := box17503_1_gram180_rightRows.map Grid.ofRows
private theorem box17503_1_gram180_right_eq : splitChild? row17503Orientation.signs box17503_1_gram180_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram180_right := by decide +kernel

private def box17503_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram180_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_1_gram181_run0 : Option (Grid 11) := box17503_1_gram181_run0Rows.map Grid.ofRows
private theorem box17503_1_gram181_run0_eq : (box17503_1_gram180_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_1_gram181_run0 := by decide +kernel

private theorem box17503_1_gram181_run : box17503_1_gram180_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_1_gram181_run0 :=
  box17503_1_gram181_run0_eq

private def box17503_1_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram181_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram181_left : Option (Grid 11) := box17503_1_gram181_leftRows.map Grid.ofRows
private theorem box17503_1_gram181_left_eq : splitChild? row17503Orientation.signs box17503_1_gram181_run0 0 0 1 8 (170019590148610) false = box17503_1_gram181_left := by decide +kernel

private def box17503_1_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram181_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram181_right : Option (Grid 11) := box17503_1_gram181_rightRows.map Grid.ofRows
private theorem box17503_1_gram181_right_eq : splitChild? row17503Orientation.signs box17503_1_gram181_run0 0 0 1 8 (170019590148610) true = box17503_1_gram181_right := by decide +kernel

private def box17503_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram181_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram182_run0 : Option (Grid 11) := box17503_1_gram182_run0Rows.map Grid.ofRows
private theorem box17503_1_gram182_run0_eq : (box17503_1_gram181_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram182_run0 := by decide +kernel

private theorem box17503_1_gram182_run : box17503_1_gram181_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram182_run0 :=
  box17503_1_gram182_run0_eq

private def box17503_1_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram182_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram182_left : Option (Grid 11) := box17503_1_gram182_leftRows.map Grid.ofRows
private theorem box17503_1_gram182_left_eq : splitChild? row17503Orientation.signs box17503_1_gram182_run0 0 0 1 10 (78446336151048) false = box17503_1_gram182_left := by decide +kernel

private def box17503_1_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram182_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram182_right : Option (Grid 11) := box17503_1_gram182_rightRows.map Grid.ofRows
private theorem box17503_1_gram182_right_eq : splitChild? row17503Orientation.signs box17503_1_gram182_run0 0 0 1 10 (78446336151048) true = box17503_1_gram182_right := by decide +kernel

private theorem box17503_1_gram183_run : box17503_1_gram182_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram182_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram182_left

private def box17503_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram182_left 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram183_left : Option (Grid 11) := box17503_1_gram183_leftRows.map Grid.ofRows
private theorem box17503_1_gram183_left_eq : splitChild? row17503Orientation.signs box17503_1_gram182_left 0 0 8 10 (-130282393000512) false = box17503_1_gram183_left := by decide +kernel

private def box17503_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram182_left 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram183_right : Option (Grid 11) := box17503_1_gram183_rightRows.map Grid.ofRows
private theorem box17503_1_gram183_right_eq : splitChild? row17503Orientation.signs box17503_1_gram182_left 0 0 8 10 (-130282393000512) true = box17503_1_gram183_right := by decide +kernel

private def box17503_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram183_left.bind (run row17503Orientation.signs 5 0x75a1a03151a882a5a381))).map Grid.toRows)
private def box17503_1_gram184_run0 : Option (Grid 11) := box17503_1_gram184_run0Rows.map Grid.ofRows
private theorem box17503_1_gram184_run0_eq : (box17503_1_gram183_left.bind (run row17503Orientation.signs 5 0x75a1a03151a882a5a381)) = box17503_1_gram184_run0 := by decide +kernel

private theorem box17503_1_gram184_run : box17503_1_gram183_left.bind (run row17503Orientation.signs 5 0x75a1a03151a882a5a381) = box17503_1_gram184_run0 :=
  box17503_1_gram184_run0_eq

private def box17503_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram184_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram184_left : Option (Grid 11) := box17503_1_gram184_leftRows.map Grid.ofRows
private theorem box17503_1_gram184_left_eq : splitChild? row17503Orientation.signs box17503_1_gram184_run0 0 0 1 8 (157490653191744) false = box17503_1_gram184_left := by decide +kernel

private def box17503_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram184_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram184_right : Option (Grid 11) := box17503_1_gram184_rightRows.map Grid.ofRows
private theorem box17503_1_gram184_right_eq : splitChild? row17503Orientation.signs box17503_1_gram184_run0 0 0 1 8 (157490653191744) true = box17503_1_gram184_right := by decide +kernel

private def box17503_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram184_left.bind (run row17503Orientation.signs 8 0x809490a2a082905295a192a1a9814081a25190312180215051a850a85187918487a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_1_gram185_run0 : Option (Grid 11) := box17503_1_gram185_run0Rows.map Grid.ofRows
private theorem box17503_1_gram185_run0_eq : (box17503_1_gram184_left.bind (run row17503Orientation.signs 8 0x809490a2a082905295a192a1a9814081a25190312180215051a850a85187918487a384a1a3819381a0818031)) = box17503_1_gram185_run0 := by decide +kernel

private def box17503_1_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram185_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905295a192a1a9814081a25190312180215051a850a8))).map Grid.toRows)
private def box17503_1_gram185_run8 : Option (Grid 11) := box17503_1_gram185_run8Rows.map Grid.ofRows
private theorem box17503_1_gram185_run8_eq : (box17503_1_gram185_run0.bind (run row17503Orientation.signs 8 0x809490a2a082905295a192a1a9814081a25190312180215051a850a8)) = box17503_1_gram185_run8 := by decide +kernel

private def box17503_1_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram185_run8.bind (run row17503Orientation.signs 6 0x809490a2a082905295a192a1))).map Grid.toRows)
private def box17503_1_gram185_run16 : Option (Grid 11) := box17503_1_gram185_run16Rows.map Grid.ofRows
private theorem box17503_1_gram185_run16_eq : (box17503_1_gram185_run8.bind (run row17503Orientation.signs 6 0x809490a2a082905295a192a1)) = box17503_1_gram185_run16 := by decide +kernel

private theorem box17503_1_gram185_run : box17503_1_gram184_left.bind (run row17503Orientation.signs 22 0x809490a2a082905295a192a1a9814081a25190312180215051a850a85187918487a384a1a3819381a0818031) = box17503_1_gram185_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2a082905295a192a1a9814081a25190312180215051a850a85187918487a384a1a3819381a0818031 box17503_1_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2a082905295a192a1a9814081a25190312180215051a850a8 box17503_1_gram185_run8_eq (box17503_1_gram185_run16_eq))

def box17503_1_gram185 : Tree 11 := .close 22 0x809490a2a082905295a192a1a9814081a25190312180215051a850a85187918487a384a1a3819381a0818031
private theorem box17503_1_gram185_checked : box17503_1_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram184_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram185_run (by decide +kernel)

private def box17503_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram184_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram186_run0 : Option (Grid 11) := box17503_1_gram186_run0Rows.map Grid.ofRows
private theorem box17503_1_gram186_run0_eq : (box17503_1_gram184_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a051a85187918487a384a1a381a0818031)) = box17503_1_gram186_run0 := by decide +kernel

private def box17503_1_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram186_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0))).map Grid.toRows)
private def box17503_1_gram186_run8 : Option (Grid 11) := box17503_1_gram186_run8Rows.map Grid.ofRows
private theorem box17503_1_gram186_run8_eq : (box17503_1_gram186_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251a94121a0)) = box17503_1_gram186_run8 := by decide +kernel

private theorem box17503_1_gram186_run : box17503_1_gram184_right.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251a94121a051a85187918487a384a1a381a0818031) = box17503_1_gram186_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251a94121a051a85187918487a384a1a381a0818031 box17503_1_gram186_run0_eq (box17503_1_gram186_run8_eq)

def box17503_1_gram186 : Tree 11 := .close 15 0x927697a192a172a1a251a94121a051a85187918487a384a1a381a0818031
private theorem box17503_1_gram186_checked : box17503_1_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram184_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram186_run (by decide +kernel)

def box17503_1_gram184 : Tree 11 := .split 5 0x75a1a03151a882a5a381 1 8 (157490653191744) box17503_1_gram185 box17503_1_gram186
private theorem box17503_1_gram184_checked : box17503_1_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram183_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram184_run box17503_1_gram184_left_eq box17503_1_gram184_right_eq box17503_1_gram185_checked box17503_1_gram186_checked

private def box17503_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram183_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4708387a174a17481918487a384a1a381))).map Grid.toRows)
private def box17503_1_gram187_run0 : Option (Grid 11) := box17503_1_gram187_run0Rows.map Grid.ofRows
private theorem box17503_1_gram187_run0_eq : (box17503_1_gram183_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4708387a174a17481918487a384a1a381)) = box17503_1_gram187_run0 := by decide +kernel

private def box17503_1_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram187_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4))).map Grid.toRows)
private def box17503_1_gram187_run8 : Option (Grid 11) := box17503_1_gram187_run8Rows.map Grid.ofRows
private theorem box17503_1_gram187_run8_eq : (box17503_1_gram187_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4)) = box17503_1_gram187_run8 := by decide +kernel

private def box17503_1_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram187_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a1))).map Grid.toRows)
private def box17503_1_gram187_run16 : Option (Grid 11) := box17503_1_gram187_run16Rows.map Grid.ofRows
private theorem box17503_1_gram187_run16_eq : (box17503_1_gram187_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a974a07374a1)) = box17503_1_gram187_run16 := by decide +kernel

private theorem box17503_1_gram187_run : box17503_1_gram183_right.bind (run row17503Orientation.signs 24 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4708387a174a17481918487a384a1a381) = box17503_1_gram187_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4708387a174a17481918487a384a1a381 box17503_1_gram187_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4 box17503_1_gram187_run8_eq (box17503_1_gram187_run16_eq))

def box17503_1_gram187 : Tree 11 := .close 24 0x8051512021a950a89276a974a07374a19781a371a251725175a851a8518771a4708387a174a17481918487a384a1a381
private theorem box17503_1_gram187_checked : box17503_1_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram187_run (by decide +kernel)

def box17503_1_gram183 : Tree 11 := .split 0 0x0 8 10 (-130282393000512) box17503_1_gram184 box17503_1_gram187
private theorem box17503_1_gram183_checked : box17503_1_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram182_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram183_run box17503_1_gram183_left_eq box17503_1_gram183_right_eq box17503_1_gram184_checked box17503_1_gram187_checked

private def box17503_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram182_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4))).map Grid.toRows)
private def box17503_1_gram188_run0 : Option (Grid 11) := box17503_1_gram188_run0Rows.map Grid.ofRows
private theorem box17503_1_gram188_run0_eq : (box17503_1_gram182_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4)) = box17503_1_gram188_run0 := by decide +kernel

private theorem box17503_1_gram188_run : box17503_1_gram182_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4) = box17503_1_gram188_run0 :=
  box17503_1_gram188_run0_eq

private def box17503_1_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram188_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram188_left : Option (Grid 11) := box17503_1_gram188_leftRows.map Grid.ofRows
private theorem box17503_1_gram188_left_eq : splitChild? row17503Orientation.signs box17503_1_gram188_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram188_left := by decide +kernel

private def box17503_1_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram188_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram188_right : Option (Grid 11) := box17503_1_gram188_rightRows.map Grid.ofRows
private theorem box17503_1_gram188_right_eq : splitChild? row17503Orientation.signs box17503_1_gram188_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram188_right := by decide +kernel

private def box17503_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram188_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1))).map Grid.toRows)
private def box17503_1_gram189_run0 : Option (Grid 11) := box17503_1_gram189_run0Rows.map Grid.ofRows
private theorem box17503_1_gram189_run0_eq : (box17503_1_gram188_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1)) = box17503_1_gram189_run0 := by decide +kernel

private theorem box17503_1_gram189_run : box17503_1_gram188_left.bind (run row17503Orientation.signs 8 0xa041403154a1438153a882a5a28584a1) = box17503_1_gram189_run0 :=
  box17503_1_gram189_run0_eq

private def box17503_1_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram189_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram189_left : Option (Grid 11) := box17503_1_gram189_leftRows.map Grid.ofRows
private theorem box17503_1_gram189_left_eq : splitChild? row17503Orientation.signs box17503_1_gram189_run0 0 0 1 8 (157490653191744) false = box17503_1_gram189_left := by decide +kernel

private def box17503_1_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram189_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram189_right : Option (Grid 11) := box17503_1_gram189_rightRows.map Grid.ofRows
private theorem box17503_1_gram189_right_eq : splitChild? row17503Orientation.signs box17503_1_gram189_run0 0 0 1 8 (157490653191744) true = box17503_1_gram189_right := by decide +kernel

private def box17503_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram189_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram190_run0 : Option (Grid 11) := box17503_1_gram190_run0Rows.map Grid.ofRows
private theorem box17503_1_gram190_run0_eq : (box17503_1_gram189_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031)) = box17503_1_gram190_run0 := by decide +kernel

private def box17503_1_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram190_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a8))).map Grid.toRows)
private def box17503_1_gram190_run8 : Option (Grid 11) := box17503_1_gram190_run8Rows.map Grid.ofRows
private theorem box17503_1_gram190_run8_eq : (box17503_1_gram190_run0.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a8)) = box17503_1_gram190_run8 := by decide +kernel

private theorem box17503_1_gram190_run : box17503_1_gram189_left.bind (run row17503Orientation.signs 16 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031) = box17503_1_gram190_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031 box17503_1_gram190_run0_eq (box17503_1_gram190_run8_eq)

def box17503_1_gram190 : Tree 11 := .close 16 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a0818031
private theorem box17503_1_gram190_checked : box17503_1_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram189_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram190_run (by decide +kernel)

private def box17503_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram189_right.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a851a850a887a37453a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram191_run0 : Option (Grid 11) := box17503_1_gram191_run0Rows.map Grid.ofRows
private theorem box17503_1_gram191_run0_eq : (box17503_1_gram189_right.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a851a850a887a37453a3814381a0818031)) = box17503_1_gram191_run0 := by decide +kernel

private def box17503_1_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram191_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a8))).map Grid.toRows)
private def box17503_1_gram191_run8 : Option (Grid 11) := box17503_1_gram191_run8Rows.map Grid.ofRows
private theorem box17503_1_gram191_run8_eq : (box17503_1_gram191_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a8)) = box17503_1_gram191_run8 := by decide +kernel

private def box17503_1_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram191_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a1))).map Grid.toRows)
private def box17503_1_gram191_run16 : Option (Grid 11) := box17503_1_gram191_run16Rows.map Grid.ofRows
private theorem box17503_1_gram191_run16_eq : (box17503_1_gram191_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a772969276a28571a497a192a1)) = box17503_1_gram191_run16 := by decide +kernel

private def box17503_1_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram191_run16.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_1_gram191_run24 : Option (Grid 11) := box17503_1_gram191_run24Rows.map Grid.ofRows
private theorem box17503_1_gram191_run24_eq : (box17503_1_gram191_run16.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_1_gram191_run24 := by decide +kernel

private theorem box17503_1_gram191_run : box17503_1_gram189_right.bind (run row17503Orientation.signs 26 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a851a850a887a37453a3814381a0818031) = box17503_1_gram191_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a851a850a887a37453a3814381a0818031 box17503_1_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a8 box17503_1_gram191_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a821a772969276a28571a497a192a1 box17503_1_gram191_run16_eq (box17503_1_gram191_run24_eq)))

def box17503_1_gram191 : Tree 11 := .close 26 0x321021a932a821a772969276a28571a497a192a172a17481a251a94182a021a0512091a851a850a887a37453a3814381a0818031
private theorem box17503_1_gram191_checked : box17503_1_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram189_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram191_run (by decide +kernel)

def box17503_1_gram189 : Tree 11 := .split 8 0xa041403154a1438153a882a5a28584a1 1 8 (157490653191744) box17503_1_gram190 box17503_1_gram191
private theorem box17503_1_gram189_checked : box17503_1_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram188_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram189_run box17503_1_gram189_left_eq box17503_1_gram189_right_eq box17503_1_gram190_checked box17503_1_gram191_checked

private def box17503_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram188_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a25151a875a154a1512050a8a081a031a381))).map Grid.toRows)
private def box17503_1_gram192_run0 : Option (Grid 11) := box17503_1_gram192_run0Rows.map Grid.ofRows
private theorem box17503_1_gram192_run0_eq : (box17503_1_gram188_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a25151a875a154a1512050a8a081a031a381)) = box17503_1_gram192_run0 := by decide +kernel

private def box17503_1_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram192_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a251))).map Grid.toRows)
private def box17503_1_gram192_run8 : Option (Grid 11) := box17503_1_gram192_run8Rows.map Grid.ofRows
private theorem box17503_1_gram192_run8_eq : (box17503_1_gram192_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a251)) = box17503_1_gram192_run8 := by decide +kernel

private def box17503_1_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram192_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a3717251))).map Grid.toRows)
private def box17503_1_gram192_run16 : Option (Grid 11) := box17503_1_gram192_run16Rows.map Grid.ofRows
private theorem box17503_1_gram192_run16_eq : (box17503_1_gram192_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974a3717251)) = box17503_1_gram192_run16 := by decide +kernel

private theorem box17503_1_gram192_run : box17503_1_gram188_right.bind (run row17503Orientation.signs 24 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a25151a875a154a1512050a8a081a031a381) = box17503_1_gram192_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a25151a875a154a1512050a8a081a031a381 box17503_1_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a251 box17503_1_gram192_run8_eq (box17503_1_gram192_run16_eq))

def box17503_1_gram192 : Tree 11 := .close 24 0x312021a932a89276a285a974a371725182a082a597a471a475a174a17451a25151a875a154a1512050a8a081a031a381
private theorem box17503_1_gram192_checked : box17503_1_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram188_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram192_run (by decide +kernel)

def box17503_1_gram188 : Tree 11 := .split 4 0x75a151a891a451a4 8 10 (-130282393000512) box17503_1_gram189 box17503_1_gram192
private theorem box17503_1_gram188_checked : box17503_1_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram182_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram188_run box17503_1_gram188_left_eq box17503_1_gram188_right_eq box17503_1_gram189_checked box17503_1_gram192_checked

def box17503_1_gram182 : Tree 11 := .split 1 0x8031 1 10 (78446336151048) box17503_1_gram183 box17503_1_gram188
private theorem box17503_1_gram182_checked : box17503_1_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram181_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram182_run box17503_1_gram182_left_eq box17503_1_gram182_right_eq box17503_1_gram183_checked box17503_1_gram188_checked

private def box17503_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram181_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_1_gram193_run0 : Option (Grid 11) := box17503_1_gram193_run0Rows.map Grid.ofRows
private theorem box17503_1_gram193_run0_eq : (box17503_1_gram181_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_1_gram193_run0 := by decide +kernel

private theorem box17503_1_gram193_run : box17503_1_gram181_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_1_gram193_run0 :=
  box17503_1_gram193_run0_eq

private def box17503_1_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram193_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram193_left : Option (Grid 11) := box17503_1_gram193_leftRows.map Grid.ofRows
private theorem box17503_1_gram193_left_eq : splitChild? row17503Orientation.signs box17503_1_gram193_run0 0 0 1 10 (78446336151048) false = box17503_1_gram193_left := by decide +kernel

private def box17503_1_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram193_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram193_right : Option (Grid 11) := box17503_1_gram193_rightRows.map Grid.ofRows
private theorem box17503_1_gram193_right_eq : splitChild? row17503Orientation.signs box17503_1_gram193_run0 0 0 1 10 (78446336151048) true = box17503_1_gram193_right := by decide +kernel

private def box17503_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram193_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_1_gram194_run0 : Option (Grid 11) := box17503_1_gram194_run0Rows.map Grid.ofRows
private theorem box17503_1_gram194_run0_eq : (box17503_1_gram193_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_1_gram194_run0 := by decide +kernel

private theorem box17503_1_gram194_run : box17503_1_gram193_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_1_gram194_run0 :=
  box17503_1_gram194_run0_eq

private def box17503_1_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram194_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram194_left : Option (Grid 11) := box17503_1_gram194_leftRows.map Grid.ofRows
private theorem box17503_1_gram194_left_eq : splitChild? row17503Orientation.signs box17503_1_gram194_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram194_left := by decide +kernel

private def box17503_1_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram194_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram194_right : Option (Grid 11) := box17503_1_gram194_rightRows.map Grid.ofRows
private theorem box17503_1_gram194_right_eq : splitChild? row17503Orientation.signs box17503_1_gram194_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram194_right := by decide +kernel

private def box17503_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram194_left.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0512053a891a851a850a8a28584a1a081))).map Grid.toRows)
private def box17503_1_gram195_run0 : Option (Grid 11) := box17503_1_gram195_run0Rows.map Grid.ofRows
private theorem box17503_1_gram195_run0_eq : (box17503_1_gram194_left.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0512053a891a851a850a8a28584a1a081)) = box17503_1_gram195_run0 := by decide +kernel

private def box17503_1_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram195_run0.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0))).map Grid.toRows)
private def box17503_1_gram195_run8 : Option (Grid 11) := box17503_1_gram195_run8Rows.map Grid.ofRows
private theorem box17503_1_gram195_run8_eq : (box17503_1_gram195_run0.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0)) = box17503_1_gram195_run8 := by decide +kernel

private def box17503_1_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram195_run8.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041))).map Grid.toRows)
private def box17503_1_gram195_run16 : Option (Grid 11) := box17503_1_gram195_run16Rows.map Grid.ofRows
private theorem box17503_1_gram195_run16_eq : (box17503_1_gram195_run8.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041)) = box17503_1_gram195_run16 := by decide +kernel

private def box17503_1_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram195_run16.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a761946052))).map Grid.toRows)
private def box17503_1_gram195_run24 : Option (Grid 11) := box17503_1_gram195_run24Rows.map Grid.ofRows
private theorem box17503_1_gram195_run24_eq : (box17503_1_gram195_run16.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a761946052)) = box17503_1_gram195_run24 := by decide +kernel

private def box17503_1_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram195_run24.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a67165716120))).map Grid.toRows)
private def box17503_1_gram195_run32 : Option (Grid 11) := box17503_1_gram195_run32Rows.map Grid.ofRows
private theorem box17503_1_gram195_run32_eq : (box17503_1_gram195_run24.bind (run row17503Orientation.signs 8 0xa085506260a1a671657161a9619464806052a67165716120)) = box17503_1_gram195_run32 := by decide +kernel

private def box17503_1_gram195_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram195_run32.bind (run row17503Orientation.signs 4 0xa085506260a1a671))).map Grid.toRows)
private def box17503_1_gram195_run40 : Option (Grid 11) := box17503_1_gram195_run40Rows.map Grid.ofRows
private theorem box17503_1_gram195_run40_eq : (box17503_1_gram195_run32.bind (run row17503Orientation.signs 4 0xa085506260a1a671)) = box17503_1_gram195_run40 := by decide +kernel

private theorem box17503_1_gram195_run : box17503_1_gram194_left.bind (run row17503Orientation.signs 44 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0512053a891a851a850a8a28584a1a081) = box17503_1_gram195_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0512053a891a851a850a8a28584a1a081 box17503_1_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0 box17503_1_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041 box17503_1_gram195_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a761946052 box17503_1_gram195_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa085506260a1a671657161a9619464806052a67165716120 box17503_1_gram195_run32_eq (box17503_1_gram195_run40_eq)))))

def box17503_1_gram195 : Tree 11 := .close 44 0xa085506260a1a671657161a9619464806052a671657161206194a67460526571612064a76194605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a94121a0512053a891a851a850a8a28584a1a081
private theorem box17503_1_gram195_checked : box17503_1_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram195_run (by decide +kernel)

private theorem box17503_1_gram196_run : box17503_1_gram194_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram194_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram194_right

private def box17503_1_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram194_right 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram196_left : Option (Grid 11) := box17503_1_gram196_leftRows.map Grid.ofRows
private theorem box17503_1_gram196_left_eq : splitChild? row17503Orientation.signs box17503_1_gram194_right 0 0 1 8 (182548527105476) false = box17503_1_gram196_left := by decide +kernel

private def box17503_1_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram194_right 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram196_right : Option (Grid 11) := box17503_1_gram196_rightRows.map Grid.ofRows
private theorem box17503_1_gram196_right_eq : splitChild? row17503Orientation.signs box17503_1_gram194_right 0 0 1 8 (182548527105476) true = box17503_1_gram196_right := by decide +kernel

private def box17503_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram196_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a0512051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram197_run0 : Option (Grid 11) := box17503_1_gram197_run0Rows.map Grid.ofRows
private theorem box17503_1_gram197_run0_eq : (box17503_1_gram196_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a0512051a850a8918487a384a1a381a0818031)) = box17503_1_gram197_run0 := by decide +kernel

private def box17503_1_gram197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram197_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a05120))).map Grid.toRows)
private def box17503_1_gram197_run8 : Option (Grid 11) := box17503_1_gram197_run8Rows.map Grid.ofRows
private theorem box17503_1_gram197_run8_eq : (box17503_1_gram197_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a05120)) = box17503_1_gram197_run8 := by decide +kernel

private def box17503_1_gram197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram197_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a1))).map Grid.toRows)
private def box17503_1_gram197_run16 : Option (Grid 11) := box17503_1_gram197_run16Rows.map Grid.ofRows
private theorem box17503_1_gram197_run16_eq : (box17503_1_gram197_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a251873121a051a87296927671a4a97497a1)) = box17503_1_gram197_run16 := by decide +kernel

private def box17503_1_gram197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram197_run16.bind (run row17503Orientation.signs 5 0x976292a172a19781a251))).map Grid.toRows)
private def box17503_1_gram197_run24 : Option (Grid 11) := box17503_1_gram197_run24Rows.map Grid.ofRows
private theorem box17503_1_gram197_run24_eq : (box17503_1_gram197_run16.bind (run row17503Orientation.signs 5 0x976292a172a19781a251)) = box17503_1_gram197_run24 := by decide +kernel

private theorem box17503_1_gram197_run : box17503_1_gram196_left.bind (run row17503Orientation.signs 29 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a0512051a850a8918487a384a1a381a0818031) = box17503_1_gram197_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a0512051a850a8918487a384a1a381a0818031 box17503_1_gram197_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a05120 box17503_1_gram197_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976292a172a19781a251873121a051a87296927671a4a97497a1 box17503_1_gram197_run16_eq (box17503_1_gram197_run24_eq)))

def box17503_1_gram197 : Tree 11 := .close 29 0x976292a172a19781a251873121a051a87296927671a4a97497a174a192a172a17481a251a94121a0512051a850a8918487a384a1a381a0818031
private theorem box17503_1_gram197_checked : box17503_1_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram196_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram197_run (by decide +kernel)

private def box17503_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram196_right.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a0512091a851a850a840a14381a08184318031))).map Grid.toRows)
private def box17503_1_gram198_run0 : Option (Grid 11) := box17503_1_gram198_run0Rows.map Grid.ofRows
private theorem box17503_1_gram198_run0_eq : (box17503_1_gram196_right.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a0512091a851a850a840a14381a08184318031)) = box17503_1_gram198_run0 := by decide +kernel

private def box17503_1_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram198_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a05120))).map Grid.toRows)
private def box17503_1_gram198_run8 : Option (Grid 11) := box17503_1_gram198_run8Rows.map Grid.ofRows
private theorem box17503_1_gram198_run8_eq : (box17503_1_gram198_run0.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a05120)) = box17503_1_gram198_run8 := by decide +kernel

private def box17503_1_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram198_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a1))).map Grid.toRows)
private def box17503_1_gram198_run16 : Option (Grid 11) := box17503_1_gram198_run16Rows.map Grid.ofRows
private theorem box17503_1_gram198_run16_eq : (box17503_1_gram198_run8.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a1)) = box17503_1_gram198_run16 := by decide +kernel

private def box17503_1_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram198_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271))).map Grid.toRows)
private def box17503_1_gram198_run24 : Option (Grid 11) := box17503_1_gram198_run24Rows.map Grid.ofRows
private theorem box17503_1_gram198_run24_eq : (box17503_1_gram198_run16.bind (run row17503Orientation.signs 8 0x70a2a09270929762905292a172a170a1a271)) = box17503_1_gram198_run24 := by decide +kernel

private def box17503_1_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram198_run24.bind (run row17503Orientation.signs 1 0x70a2))).map Grid.toRows)
private def box17503_1_gram198_run32 : Option (Grid 11) := box17503_1_gram198_run32Rows.map Grid.ofRows
private theorem box17503_1_gram198_run32_eq : (box17503_1_gram198_run24.bind (run row17503Orientation.signs 1 0x70a2)) = box17503_1_gram198_run32 := by decide +kernel

private theorem box17503_1_gram198_run : box17503_1_gram196_right.bind (run row17503Orientation.signs 33 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a0512091a851a850a840a14381a08184318031) = box17503_1_gram198_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a0512091a851a850a840a14381a08184318031 box17503_1_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a05120 box17503_1_gram198_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a1 box17503_1_gram198_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x70a2a09270929762905292a172a170a1a271 box17503_1_gram198_run24_eq (box17503_1_gram198_run32_eq))))

def box17503_1_gram198 : Tree 11 := .close 33 0x70a2a09270929762905292a172a170a1a271a25121a051a872969276908497a192a172a1a251a941a0419041403121a0512091a851a850a840a14381a08184318031
private theorem box17503_1_gram198_checked : box17503_1_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram196_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram198_run (by decide +kernel)

def box17503_1_gram196 : Tree 11 := .split 0 0x0 1 8 (182548527105476) box17503_1_gram197 box17503_1_gram198
private theorem box17503_1_gram196_checked : box17503_1_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram194_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram196_run box17503_1_gram196_left_eq box17503_1_gram196_right_eq box17503_1_gram197_checked box17503_1_gram198_checked

def box17503_1_gram194 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-130282393000512) box17503_1_gram195 box17503_1_gram196
private theorem box17503_1_gram194_checked : box17503_1_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram193_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram194_run box17503_1_gram194_left_eq box17503_1_gram194_right_eq box17503_1_gram195_checked box17503_1_gram196_checked

private def box17503_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram193_right.bind (run row17503Orientation.signs 8 0xa041403175a14381904191a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_1_gram199_run0 : Option (Grid 11) := box17503_1_gram199_run0Rows.map Grid.ofRows
private theorem box17503_1_gram199_run0_eq : (box17503_1_gram193_right.bind (run row17503Orientation.signs 8 0xa041403175a14381904191a851a891a451a484a140a1a081a371)) = box17503_1_gram199_run0 := by decide +kernel

private def box17503_1_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram199_run0.bind (run row17503Orientation.signs 5 0xa041403175a143819041))).map Grid.toRows)
private def box17503_1_gram199_run8 : Option (Grid 11) := box17503_1_gram199_run8Rows.map Grid.ofRows
private theorem box17503_1_gram199_run8_eq : (box17503_1_gram199_run0.bind (run row17503Orientation.signs 5 0xa041403175a143819041)) = box17503_1_gram199_run8 := by decide +kernel

private theorem box17503_1_gram199_run : box17503_1_gram193_right.bind (run row17503Orientation.signs 13 0xa041403175a14381904191a851a891a451a484a140a1a081a371) = box17503_1_gram199_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa041403175a14381904191a851a891a451a484a140a1a081a371 box17503_1_gram199_run0_eq (box17503_1_gram199_run8_eq)

private def box17503_1_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram199_run8 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram199_left : Option (Grid 11) := box17503_1_gram199_leftRows.map Grid.ofRows
private theorem box17503_1_gram199_left_eq : splitChild? row17503Orientation.signs box17503_1_gram199_run8 0 0 8 10 (-130282393000512) false = box17503_1_gram199_left := by decide +kernel

private def box17503_1_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram199_run8 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram199_right : Option (Grid 11) := box17503_1_gram199_rightRows.map Grid.ofRows
private theorem box17503_1_gram199_right_eq : splitChild? row17503Orientation.signs box17503_1_gram199_run8 0 0 8 10 (-130282393000512) true = box17503_1_gram199_right := by decide +kernel

private def box17503_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram199_left.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a053a891a851a8a28584a1a081))).map Grid.toRows)
private def box17503_1_gram200_run0 : Option (Grid 11) := box17503_1_gram200_run0Rows.map Grid.ofRows
private theorem box17503_1_gram200_run0_eq : (box17503_1_gram199_left.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a053a891a851a8a28584a1a081)) = box17503_1_gram200_run0 := by decide +kernel

private def box17503_1_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run0.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381))).map Grid.toRows)
private def box17503_1_gram200_run8 : Option (Grid 11) := box17503_1_gram200_run8Rows.map Grid.ofRows
private theorem box17503_1_gram200_run8_eq : (box17503_1_gram200_run0.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381)) = box17503_1_gram200_run8 := by decide +kernel

private def box17503_1_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run8.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a041403151987296))).map Grid.toRows)
private def box17503_1_gram200_run16 : Option (Grid 11) := box17503_1_gram200_run16Rows.map Grid.ofRows
private theorem box17503_1_gram200_run16_eq : (box17503_1_gram200_run8.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a041403151987296)) = box17503_1_gram200_run16 := by decide +kernel

private def box17503_1_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run16.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a49543))).map Grid.toRows)
private def box17503_1_gram200_run24 : Option (Grid 11) := box17503_1_gram200_run24Rows.map Grid.ofRows
private theorem box17503_1_gram200_run24_eq : (box17503_1_gram200_run16.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a49543)) = box17503_1_gram200_run24 := by decide +kernel

private def box17503_1_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run24.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a1))).map Grid.toRows)
private def box17503_1_gram200_run32 : Option (Grid 11) := box17503_1_gram200_run32Rows.map Grid.ofRows
private theorem box17503_1_gram200_run32_eq : (box17503_1_gram200_run24.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a1)) = box17503_1_gram200_run32 := by decide +kernel

private def box17503_1_gram200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run32.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a25182317521))).map Grid.toRows)
private def box17503_1_gram200_run40 : Option (Grid 11) := box17503_1_gram200_run40Rows.map Grid.ofRows
private theorem box17503_1_gram200_run40_eq : (box17503_1_gram200_run32.bind (run row17503Orientation.signs 8 0x927672a5a28575a192a1a271a25182317521)) = box17503_1_gram200_run40 := by decide +kernel

private def box17503_1_gram200_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram200_run40.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_1_gram200_run48 : Option (Grid 11) := box17503_1_gram200_run48Rows.map Grid.ofRows
private theorem box17503_1_gram200_run48_eq : (box17503_1_gram200_run40.bind (run row17503Orientation.signs 1 0x9276)) = box17503_1_gram200_run48 := by decide +kernel

private theorem box17503_1_gram200_run : box17503_1_gram199_left.bind (run row17503Orientation.signs 49 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a053a891a851a8a28584a1a081) = box17503_1_gram200_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a053a891a851a8a28584a1a081 box17503_1_gram200_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381 box17503_1_gram200_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a041403151987296 box17503_1_gram200_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a49543 box17503_1_gram200_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a1 box17503_1_gram200_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x927672a5a28575a192a1a271a25182317521 box17503_1_gram200_run40_eq (box17503_1_gram200_run48_eq))))))

def box17503_1_gram200 : Tree 11 := .close 49 0x927672a5a28575a192a1a271a251823175212130321032a85198729682a5954354a192a1a371a27121a053a8519871a4954374a154a1a271a341a0414031519872967453954397a154a192a172a193814381a94121a053a891a851a8a28584a1a081
private theorem box17503_1_gram200_checked : box17503_1_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram200_run (by decide +kernel)

private def box17503_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram199_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8))).map Grid.toRows)
private def box17503_1_gram201_run0 : Option (Grid 11) := box17503_1_gram201_run0Rows.map Grid.ofRows
private theorem box17503_1_gram201_run0_eq : (box17503_1_gram199_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8)) = box17503_1_gram201_run0 := by decide +kernel

private theorem box17503_1_gram201_run : box17503_1_gram199_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8) = box17503_1_gram201_run0 :=
  box17503_1_gram201_run0_eq

private def box17503_1_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram201_run0 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram201_left : Option (Grid 11) := box17503_1_gram201_leftRows.map Grid.ofRows
private theorem box17503_1_gram201_left_eq : splitChild? row17503Orientation.signs box17503_1_gram201_run0 0 0 1 8 (182548527105476) false = box17503_1_gram201_left := by decide +kernel

private def box17503_1_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram201_run0 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram201_right : Option (Grid 11) := box17503_1_gram201_rightRows.map Grid.ofRows
private theorem box17503_1_gram201_right_eq : splitChild? row17503Orientation.signs box17503_1_gram201_run0 0 0 1 8 (182548527105476) true = box17503_1_gram201_right := by decide +kernel

private def box17503_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram201_left.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a0837453954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram202_run0 : Option (Grid 11) := box17503_1_gram202_run0Rows.map Grid.ofRows
private theorem box17503_1_gram202_run0_eq : (box17503_1_gram201_left.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a0837453954384a1a38193814381a0818031)) = box17503_1_gram202_run0 := by decide +kernel

private def box17503_1_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram202_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a083))).map Grid.toRows)
private def box17503_1_gram202_run8 : Option (Grid 11) := box17503_1_gram202_run8Rows.map Grid.ofRows
private theorem box17503_1_gram202_run8_eq : (box17503_1_gram202_run0.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a083)) = box17503_1_gram202_run8 := by decide +kernel

private def box17503_1_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram202_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081))).map Grid.toRows)
private def box17503_1_gram202_run16 : Option (Grid 11) := box17503_1_gram202_run16Rows.map Grid.ofRows
private theorem box17503_1_gram202_run16_eq : (box17503_1_gram202_run8.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081)) = box17503_1_gram202_run16 := by decide +kernel

private def box17503_1_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram202_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276))).map Grid.toRows)
private def box17503_1_gram202_run24 : Option (Grid 11) := box17503_1_gram202_run24Rows.map Grid.ofRows
private theorem box17503_1_gram202_run24_eq : (box17503_1_gram202_run16.bind (run row17503Orientation.signs 8 0x8094409390a2a092905292a1a251a941403121a091a850a89276)) = box17503_1_gram202_run24 := by decide +kernel

private def box17503_1_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram202_run24.bind (run row17503Orientation.signs 5 0x8094409390a2a0929052))).map Grid.toRows)
private def box17503_1_gram202_run32 : Option (Grid 11) := box17503_1_gram202_run32Rows.map Grid.ofRows
private theorem box17503_1_gram202_run32_eq : (box17503_1_gram202_run24.bind (run row17503Orientation.signs 5 0x8094409390a2a0929052)) = box17503_1_gram202_run32 := by decide +kernel

private theorem box17503_1_gram202_run : box17503_1_gram201_left.bind (run row17503Orientation.signs 37 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a0837453954384a1a38193814381a0818031) = box17503_1_gram202_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a0837453954384a1a38193814381a0818031 box17503_1_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a083 box17503_1_gram202_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081 box17503_1_gram202_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094409390a2a092905292a1a251a941403121a091a850a89276 box17503_1_gram202_run24_eq (box17503_1_gram202_run32_eq))))

def box17503_1_gram202 : Tree 11 := .close 37 0x8094409390a2a092905292a1a251a941403121a091a850a89276a9859084954354a172a190a14381a081a251a041403121a051a8519871a4a0837453954384a1a38193814381a0818031
private theorem box17503_1_gram202_checked : box17503_1_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram201_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram202_run (by decide +kernel)

private def box17503_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram201_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a0818031))).map Grid.toRows)
private def box17503_1_gram203_run0 : Option (Grid 11) := box17503_1_gram203_run0Rows.map Grid.ofRows
private theorem box17503_1_gram203_run0_eq : (box17503_1_gram201_right.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a0818031)) = box17503_1_gram203_run0 := by decide +kernel

private def box17503_1_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram203_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031))).map Grid.toRows)
private def box17503_1_gram203_run8 : Option (Grid 11) := box17503_1_gram203_run8Rows.map Grid.ofRows
private theorem box17503_1_gram203_run8_eq : (box17503_1_gram203_run0.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031)) = box17503_1_gram203_run8 := by decide +kernel

private def box17503_1_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram203_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a985))).map Grid.toRows)
private def box17503_1_gram203_run16 : Option (Grid 11) := box17503_1_gram203_run16Rows.map Grid.ofRows
private theorem box17503_1_gram203_run16_eq : (box17503_1_gram203_run8.bind (run row17503Orientation.signs 8 0x927697a492a1a2517251a94121a091a85198a985)) = box17503_1_gram203_run16 := by decide +kernel

private def box17503_1_gram203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram203_run16.bind (run row17503Orientation.signs 2 0x927697a4))).map Grid.toRows)
private def box17503_1_gram203_run24 : Option (Grid 11) := box17503_1_gram203_run24Rows.map Grid.ofRows
private theorem box17503_1_gram203_run24_eq : (box17503_1_gram203_run16.bind (run row17503Orientation.signs 2 0x927697a4)) = box17503_1_gram203_run24 := by decide +kernel

private theorem box17503_1_gram203_run : box17503_1_gram201_right.bind (run row17503Orientation.signs 26 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a0818031) = box17503_1_gram203_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a0818031 box17503_1_gram203_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031 box17503_1_gram203_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a492a1a2517251a94121a091a85198a985 box17503_1_gram203_run16_eq (box17503_1_gram203_run24_eq)))

def box17503_1_gram203 : Tree 11 := .close 26 0x927697a492a1a2517251a94121a091a85198a98571a4954375a174a154a19381a0414031512091a851a850a874534381a0818031
private theorem box17503_1_gram203_checked : box17503_1_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram201_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram203_run (by decide +kernel)

def box17503_1_gram201 : Tree 11 := .split 6 0x97a154a1a94153a891a851a8 1 8 (182548527105476) box17503_1_gram202 box17503_1_gram203
private theorem box17503_1_gram201_checked : box17503_1_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram199_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram201_run box17503_1_gram201_left_eq box17503_1_gram201_right_eq box17503_1_gram202_checked box17503_1_gram203_checked

def box17503_1_gram199 : Tree 11 := .split 13 0xa041403175a14381904191a851a891a451a484a140a1a081a371 8 10 (-130282393000512) box17503_1_gram200 box17503_1_gram201
private theorem box17503_1_gram199_checked : box17503_1_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram193_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram199_run box17503_1_gram199_left_eq box17503_1_gram199_right_eq box17503_1_gram200_checked box17503_1_gram201_checked

def box17503_1_gram193 : Tree 11 := .split 2 0x84318031 1 10 (78446336151048) box17503_1_gram194 box17503_1_gram199
private theorem box17503_1_gram193_checked : box17503_1_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram193_run box17503_1_gram193_left_eq box17503_1_gram193_right_eq box17503_1_gram194_checked box17503_1_gram199_checked

def box17503_1_gram181 : Tree 11 := .split 2 0x75a8a285 1 8 (170019590148610) box17503_1_gram182 box17503_1_gram193
private theorem box17503_1_gram181_checked : box17503_1_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram180_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram181_run box17503_1_gram181_left_eq box17503_1_gram181_right_eq box17503_1_gram182_checked box17503_1_gram193_checked

private def box17503_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram180_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_1_gram204_run0 : Option (Grid 11) := box17503_1_gram204_run0Rows.map Grid.ofRows
private theorem box17503_1_gram204_run0_eq : (box17503_1_gram180_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_1_gram204_run0 := by decide +kernel

private theorem box17503_1_gram204_run : box17503_1_gram180_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_1_gram204_run0 :=
  box17503_1_gram204_run0_eq

private def box17503_1_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram204_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram204_left : Option (Grid 11) := box17503_1_gram204_leftRows.map Grid.ofRows
private theorem box17503_1_gram204_left_eq : splitChild? row17503Orientation.signs box17503_1_gram204_run0 0 0 1 8 (170019590148610) false = box17503_1_gram204_left := by decide +kernel

private def box17503_1_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram204_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram204_right : Option (Grid 11) := box17503_1_gram204_rightRows.map Grid.ofRows
private theorem box17503_1_gram204_right_eq : splitChild? row17503Orientation.signs box17503_1_gram204_run0 0 0 1 8 (170019590148610) true = box17503_1_gram204_right := by decide +kernel

private def box17503_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram204_left.bind (run row17503Orientation.signs 7 0x5183408153a851a884a1a3818031))).map Grid.toRows)
private def box17503_1_gram205_run0 : Option (Grid 11) := box17503_1_gram205_run0Rows.map Grid.ofRows
private theorem box17503_1_gram205_run0_eq : (box17503_1_gram204_left.bind (run row17503Orientation.signs 7 0x5183408153a851a884a1a3818031)) = box17503_1_gram205_run0 := by decide +kernel

private theorem box17503_1_gram205_run : box17503_1_gram204_left.bind (run row17503Orientation.signs 7 0x5183408153a851a884a1a3818031) = box17503_1_gram205_run0 :=
  box17503_1_gram205_run0_eq

private def box17503_1_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram205_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram205_left : Option (Grid 11) := box17503_1_gram205_leftRows.map Grid.ofRows
private theorem box17503_1_gram205_left_eq : splitChild? row17503Orientation.signs box17503_1_gram205_run0 0 0 1 10 (78446336151048) false = box17503_1_gram205_left := by decide +kernel

private def box17503_1_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram205_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram205_right : Option (Grid 11) := box17503_1_gram205_rightRows.map Grid.ofRows
private theorem box17503_1_gram205_right_eq : splitChild? row17503Orientation.signs box17503_1_gram205_run0 0 0 1 10 (78446336151048) true = box17503_1_gram205_right := by decide +kernel

private def box17503_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram205_left.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a85187918487a375a184a1a381a081a041))).map Grid.toRows)
private def box17503_1_gram206_run0 : Option (Grid 11) := box17503_1_gram206_run0Rows.map Grid.ofRows
private theorem box17503_1_gram206_run0_eq : (box17503_1_gram205_left.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a85187918487a375a184a1a381a081a041)) = box17503_1_gram206_run0 := by decide +kernel

private def box17503_1_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram206_run0.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a8))).map Grid.toRows)
private def box17503_1_gram206_run8 : Option (Grid 11) := box17503_1_gram206_run8Rows.map Grid.ofRows
private theorem box17503_1_gram206_run8_eq : (box17503_1_gram206_run0.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a8)) = box17503_1_gram206_run8 := by decide +kernel

private def box17503_1_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram206_run8.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a087))).map Grid.toRows)
private def box17503_1_gram206_run16 : Option (Grid 11) := box17503_1_gram206_run16Rows.map Grid.ofRows
private theorem box17503_1_gram206_run16_eq : (box17503_1_gram206_run8.bind (run row17503Orientation.signs 8 0x21a99276a2857285a97475a174a1978182a021a0a087)) = box17503_1_gram206_run16 := by decide +kernel

private def box17503_1_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram206_run16.bind (run row17503Orientation.signs 3 0x21a99276a285))).map Grid.toRows)
private def box17503_1_gram206_run24 : Option (Grid 11) := box17503_1_gram206_run24Rows.map Grid.ofRows
private theorem box17503_1_gram206_run24_eq : (box17503_1_gram206_run16.bind (run row17503Orientation.signs 3 0x21a99276a285)) = box17503_1_gram206_run24 := by decide +kernel

private theorem box17503_1_gram206_run : box17503_1_gram205_left.bind (run row17503Orientation.signs 27 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a85187918487a375a184a1a381a081a041) = box17503_1_gram206_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a85187918487a375a184a1a381a081a041 box17503_1_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a8 box17503_1_gram206_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a99276a2857285a97475a174a1978182a021a0a087 box17503_1_gram206_run16_eq (box17503_1_gram206_run24_eq)))

def box17503_1_gram206 : Tree 11 := .close 27 0x21a99276a2857285a97475a174a1978182a021a0a08771a4918387a174a174819381a25151a85187918487a375a184a1a381a081a041
private theorem box17503_1_gram206_checked : box17503_1_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram205_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram206_run (by decide +kernel)

private def box17503_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram205_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a851a4918487a384a1a381a081a371a031))).map Grid.toRows)
private def box17503_1_gram207_run0 : Option (Grid 11) := box17503_1_gram207_run0Rows.map Grid.ofRows
private theorem box17503_1_gram207_run0_eq : (box17503_1_gram205_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a851a4918487a384a1a381a081a371a031)) = box17503_1_gram207_run0 := by decide +kernel

private def box17503_1_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram207_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a8))).map Grid.toRows)
private def box17503_1_gram207_run8 : Option (Grid 11) := box17503_1_gram207_run8Rows.map Grid.ofRows
private theorem box17503_1_gram207_run8_eq : (box17503_1_gram207_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a8)) = box17503_1_gram207_run8 := by decide +kernel

private def box17503_1_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram207_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a1))).map Grid.toRows)
private def box17503_1_gram207_run16 : Option (Grid 11) := box17503_1_gram207_run16Rows.map Grid.ofRows
private theorem box17503_1_gram207_run16_eq : (box17503_1_gram207_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a1)) = box17503_1_gram207_run16 := by decide +kernel

private def box17503_1_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram207_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1))).map Grid.toRows)
private def box17503_1_gram207_run24 : Option (Grid 11) := box17503_1_gram207_run24Rows.map Grid.ofRows
private theorem box17503_1_gram207_run24_eq : (box17503_1_gram207_run16.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1)) = box17503_1_gram207_run24 := by decide +kernel

private def box17503_1_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram207_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a921213051203210))).map Grid.toRows)
private def box17503_1_gram207_run32 : Option (Grid 11) := box17503_1_gram207_run32Rows.map Grid.ofRows
private theorem box17503_1_gram207_run32_eq : (box17503_1_gram207_run24.bind (run row17503Orientation.signs 8 0xa94292a142a1a2514251a921213051203210)) = box17503_1_gram207_run32 := by decide +kernel

private def box17503_1_gram207_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram207_run32.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_1_gram207_run40 : Option (Grid 11) := box17503_1_gram207_run40Rows.map Grid.ofRows
private theorem box17503_1_gram207_run40_eq : (box17503_1_gram207_run32.bind (run row17503Orientation.signs 1 0xa942)) = box17503_1_gram207_run40 := by decide +kernel

private theorem box17503_1_gram207_run : box17503_1_gram205_right.bind (run row17503Orientation.signs 41 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a851a4918487a384a1a381a081a371a031) = box17503_1_gram207_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a851a4918487a384a1a381a081a371a031 box17503_1_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a8 box17503_1_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a1 box17503_1_gram207_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1 box17503_1_gram207_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a2514251a921213051203210 box17503_1_gram207_run32_eq (box17503_1_gram207_run40_eq)))))

def box17503_1_gram207 : Tree 11 := .close 41 0xa94292a142a1a2514251a92121305120321021a950a842969276a28597a4a97474a1725182a0518782a597a471a475a174a17481a25151a85187a08787a175a175a851a4918487a384a1a381a081a371a031
private theorem box17503_1_gram207_checked : box17503_1_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram205_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram207_run (by decide +kernel)

def box17503_1_gram205 : Tree 11 := .split 7 0x5183408153a851a884a1a3818031 1 10 (78446336151048) box17503_1_gram206 box17503_1_gram207
private theorem box17503_1_gram205_checked : box17503_1_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram204_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram205_run box17503_1_gram205_left_eq box17503_1_gram205_right_eq box17503_1_gram206_checked box17503_1_gram207_checked

private def box17503_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram204_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
private def box17503_1_gram208_run0 : Option (Grid 11) := box17503_1_gram208_run0Rows.map Grid.ofRows
private theorem box17503_1_gram208_run0_eq : (box17503_1_gram204_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_1_gram208_run0 := by decide +kernel

private theorem box17503_1_gram208_run : box17503_1_gram204_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_1_gram208_run0 :=
  box17503_1_gram208_run0_eq

private def box17503_1_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram208_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram208_left : Option (Grid 11) := box17503_1_gram208_leftRows.map Grid.ofRows
private theorem box17503_1_gram208_left_eq : splitChild? row17503Orientation.signs box17503_1_gram208_run0 0 0 1 10 (78446336151048) false = box17503_1_gram208_left := by decide +kernel

private def box17503_1_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram208_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram208_right : Option (Grid 11) := box17503_1_gram208_rightRows.map Grid.ofRows
private theorem box17503_1_gram208_right_eq : splitChild? row17503Orientation.signs box17503_1_gram208_run0 0 0 1 10 (78446336151048) true = box17503_1_gram208_right := by decide +kernel

private def box17503_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram208_left.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_1_gram209_run0 : Option (Grid 11) := box17503_1_gram209_run0Rows.map Grid.ofRows
private theorem box17503_1_gram209_run0_eq : (box17503_1_gram208_left.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_1_gram209_run0 := by decide +kernel

private theorem box17503_1_gram209_run : box17503_1_gram208_left.bind (run row17503Orientation.signs 1 0x75a1) = box17503_1_gram209_run0 :=
  box17503_1_gram209_run0_eq

private def box17503_1_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram209_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram209_left : Option (Grid 11) := box17503_1_gram209_leftRows.map Grid.ofRows
private theorem box17503_1_gram209_left_eq : splitChild? row17503Orientation.signs box17503_1_gram209_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram209_left := by decide +kernel

private def box17503_1_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram209_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram209_right : Option (Grid 11) := box17503_1_gram209_rightRows.map Grid.ofRows
private theorem box17503_1_gram209_right_eq : splitChild? row17503Orientation.signs box17503_1_gram209_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram209_right := by decide +kernel

private def box17503_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram209_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_1_gram210_run0 : Option (Grid 11) := box17503_1_gram210_run0Rows.map Grid.ofRows
private theorem box17503_1_gram210_run0_eq : (box17503_1_gram209_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_1_gram210_run0 := by decide +kernel

private theorem box17503_1_gram210_run : box17503_1_gram209_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_1_gram210_run0 :=
  box17503_1_gram210_run0_eq

private def box17503_1_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram210_run0 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram210_left : Option (Grid 11) := box17503_1_gram210_leftRows.map Grid.ofRows
private theorem box17503_1_gram210_left_eq : splitChild? row17503Orientation.signs box17503_1_gram210_run0 0 0 1 8 (182548527105476) false = box17503_1_gram210_left := by decide +kernel

private def box17503_1_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram210_run0 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram210_right : Option (Grid 11) := box17503_1_gram210_rightRows.map Grid.ofRows
private theorem box17503_1_gram210_right_eq : splitChild? row17503Orientation.signs box17503_1_gram210_run0 0 0 1 8 (182548527105476) true = box17503_1_gram210_right := by decide +kernel

private def box17503_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram210_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_1_gram211_run0 : Option (Grid 11) := box17503_1_gram211_run0Rows.map Grid.ofRows
private theorem box17503_1_gram211_run0_eq : (box17503_1_gram210_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a0818031)) = box17503_1_gram211_run0 := by decide +kernel

private def box17503_1_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram211_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981))).map Grid.toRows)
private def box17503_1_gram211_run8 : Option (Grid 11) := box17503_1_gram211_run8Rows.map Grid.ofRows
private theorem box17503_1_gram211_run8_eq : (box17503_1_gram211_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a981)) = box17503_1_gram211_run8 := by decide +kernel

private theorem box17503_1_gram211_run : box17503_1_gram210_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031) = box17503_1_gram211_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a981a251215051a850a8918484a1a0818031 box17503_1_gram211_run0_eq (box17503_1_gram211_run8_eq)

def box17503_1_gram211 : Tree 11 := .close 13 0x927697a192a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_1_gram211_checked : box17503_1_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram210_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram211_run (by decide +kernel)

private def box17503_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram210_right.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram212_run0 : Option (Grid 11) := box17503_1_gram212_run0Rows.map Grid.ofRows
private theorem box17503_1_gram212_run0_eq : (box17503_1_gram210_right.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a851a850a8918487a384a1a381a0818031)) = box17503_1_gram212_run0 := by decide +kernel

private def box17503_1_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram212_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a8))).map Grid.toRows)
private def box17503_1_gram212_run8 : Option (Grid 11) := box17503_1_gram212_run8Rows.map Grid.ofRows
private theorem box17503_1_gram212_run8_eq : (box17503_1_gram212_run0.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a8)) = box17503_1_gram212_run8 := by decide +kernel

private def box17503_1_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram212_run8.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a1))).map Grid.toRows)
private def box17503_1_gram212_run16 : Option (Grid 11) := box17503_1_gram212_run16Rows.map Grid.ofRows
private theorem box17503_1_gram212_run16_eq : (box17503_1_gram212_run8.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a1)) = box17503_1_gram212_run16 := by decide +kernel

private def box17503_1_gram212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram212_run16.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a0))).map Grid.toRows)
private def box17503_1_gram212_run24 : Option (Grid 11) := box17503_1_gram212_run24Rows.map Grid.ofRows
private theorem box17503_1_gram212_run24_eq : (box17503_1_gram212_run16.bind (run row17503Orientation.signs 8 0x92769785954375a154a192a1a2517251873121a0)) = box17503_1_gram212_run24 := by decide +kernel

private def box17503_1_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram212_run24.bind (run row17503Orientation.signs 2 0x92769785))).map Grid.toRows)
private def box17503_1_gram212_run32 : Option (Grid 11) := box17503_1_gram212_run32Rows.map Grid.ofRows
private theorem box17503_1_gram212_run32_eq : (box17503_1_gram212_run24.bind (run row17503Orientation.signs 2 0x92769785)) = box17503_1_gram212_run32 := by decide +kernel

private theorem box17503_1_gram212_run : box17503_1_gram210_right.bind (run row17503Orientation.signs 34 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a851a850a8918487a384a1a381a0818031) = box17503_1_gram212_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a851a850a8918487a384a1a381a0818031 box17503_1_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a8 box17503_1_gram212_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a1 box17503_1_gram212_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x92769785954375a154a192a1a2517251873121a0 box17503_1_gram212_run24_eq (box17503_1_gram212_run32_eq))))

def box17503_1_gram212 : Tree 11 := .close 34 0x92769785954375a154a192a1a2517251873121a051a871a49384a97497a187a175a174a174814381a251a9412150512053a891a851a850a8918487a384a1a381a0818031
private theorem box17503_1_gram212_checked : box17503_1_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram210_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram212_run (by decide +kernel)

def box17503_1_gram210 : Tree 11 := .split 3 0xa04140314381 1 8 (182548527105476) box17503_1_gram211 box17503_1_gram212
private theorem box17503_1_gram210_checked : box17503_1_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram209_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram210_run box17503_1_gram210_left_eq box17503_1_gram210_right_eq box17503_1_gram211_checked box17503_1_gram212_checked

private def box17503_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram209_right.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451a25151a8518354a1a08153a8a083a381))).map Grid.toRows)
private def box17503_1_gram213_run0 : Option (Grid 11) := box17503_1_gram213_run0Rows.map Grid.ofRows
private theorem box17503_1_gram213_run0_eq : (box17503_1_gram209_right.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451a25151a8518354a1a08153a8a083a381)) = box17503_1_gram213_run0 := by decide +kernel

private def box17503_1_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram213_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451))).map Grid.toRows)
private def box17503_1_gram213_run8 : Option (Grid 11) := box17503_1_gram213_run8Rows.map Grid.ofRows
private theorem box17503_1_gram213_run8_eq : (box17503_1_gram213_run0.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451)) = box17503_1_gram213_run8 := by decide +kernel

private def box17503_1_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram213_run8.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251))).map Grid.toRows)
private def box17503_1_gram213_run16 : Option (Grid 11) := box17503_1_gram213_run16Rows.map Grid.ofRows
private theorem box17503_1_gram213_run16_eq : (box17503_1_gram213_run8.bind (run row17503Orientation.signs 8 0x512021a9518750879276a28597a4a97475a174a17251)) = box17503_1_gram213_run16 := by decide +kernel

private def box17503_1_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram213_run16.bind (run row17503Orientation.signs 3 0x512021a95187))).map Grid.toRows)
private def box17503_1_gram213_run24 : Option (Grid 11) := box17503_1_gram213_run24Rows.map Grid.ofRows
private theorem box17503_1_gram213_run24_eq : (box17503_1_gram213_run16.bind (run row17503Orientation.signs 3 0x512021a95187)) = box17503_1_gram213_run24 := by decide +kernel

private theorem box17503_1_gram213_run : box17503_1_gram209_right.bind (run row17503Orientation.signs 27 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451a25151a8518354a1a08153a8a083a381) = box17503_1_gram213_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451a25151a8518354a1a08153a8a083a381 box17503_1_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451 box17503_1_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x512021a9518750879276a28597a4a97475a174a17251 box17503_1_gram213_run16_eq (box17503_1_gram213_run24_eq)))

def box17503_1_gram213 : Tree 11 := .close 27 0x512021a9518750879276a28597a4a97475a174a17251873182a087a597a471a475a174a17451a25151a8518354a1a08153a8a083a381
private theorem box17503_1_gram213_checked : box17503_1_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram213_run (by decide +kernel)

def box17503_1_gram209 : Tree 11 := .split 1 0x75a1 8 10 (-104364364575780) box17503_1_gram210 box17503_1_gram213
private theorem box17503_1_gram209_checked : box17503_1_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram208_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram209_run box17503_1_gram209_left_eq box17503_1_gram209_right_eq box17503_1_gram210_checked box17503_1_gram213_checked

private def box17503_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram208_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4))).map Grid.toRows)
private def box17503_1_gram214_run0 : Option (Grid 11) := box17503_1_gram214_run0Rows.map Grid.ofRows
private theorem box17503_1_gram214_run0_eq : (box17503_1_gram208_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4)) = box17503_1_gram214_run0 := by decide +kernel

private theorem box17503_1_gram214_run : box17503_1_gram208_right.bind (run row17503Orientation.signs 4 0x4031438191a451a4) = box17503_1_gram214_run0 :=
  box17503_1_gram214_run0_eq

private def box17503_1_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram214_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram214_left : Option (Grid 11) := box17503_1_gram214_leftRows.map Grid.ofRows
private theorem box17503_1_gram214_left_eq : splitChild? row17503Orientation.signs box17503_1_gram214_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram214_left := by decide +kernel

private def box17503_1_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram214_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram214_right : Option (Grid 11) := box17503_1_gram214_rightRows.map Grid.ofRows
private theorem box17503_1_gram214_right_eq : splitChild? row17503Orientation.signs box17503_1_gram214_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram214_right := by decide +kernel

private def box17503_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram214_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a891a8a28584a1))).map Grid.toRows)
private def box17503_1_gram215_run0 : Option (Grid 11) := box17503_1_gram215_run0Rows.map Grid.ofRows
private theorem box17503_1_gram215_run0_eq : (box17503_1_gram214_left.bind (run row17503Orientation.signs 8 0xa0414031504354a1438153a891a8a28584a1)) = box17503_1_gram215_run0 := by decide +kernel

private def box17503_1_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram215_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram215_run8 : Option (Grid 11) := box17503_1_gram215_run8Rows.map Grid.ofRows
private theorem box17503_1_gram215_run8_eq : (box17503_1_gram215_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram215_run8 := by decide +kernel

private theorem box17503_1_gram215_run : box17503_1_gram214_left.bind (run row17503Orientation.signs 9 0xa0414031504354a1438153a891a8a28584a1) = box17503_1_gram215_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031504354a1438153a891a8a28584a1 box17503_1_gram215_run0_eq (box17503_1_gram215_run8_eq)

private def box17503_1_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram215_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram215_left : Option (Grid 11) := box17503_1_gram215_leftRows.map Grid.ofRows
private theorem box17503_1_gram215_left_eq : splitChild? row17503Orientation.signs box17503_1_gram215_run8 0 0 1 8 (182548527105476) false = box17503_1_gram215_left := by decide +kernel

private def box17503_1_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram215_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram215_right : Option (Grid 11) := box17503_1_gram215_rightRows.map Grid.ofRows
private theorem box17503_1_gram215_right_eq : splitChild? row17503Orientation.signs box17503_1_gram215_run8 0 0 1 8 (182548527105476) true = box17503_1_gram215_right := by decide +kernel

private def box17503_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram215_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a941215075a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram216_run0 : Option (Grid 11) := box17503_1_gram216_run0Rows.map Grid.ofRows
private theorem box17503_1_gram216_run0_eq : (box17503_1_gram215_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a941215075a851a850a8918487a384a1a381a0818031)) = box17503_1_gram216_run0 := by decide +kernel

private def box17503_1_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram216_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a941215075a8))).map Grid.toRows)
private def box17503_1_gram216_run8 : Option (Grid 11) := box17503_1_gram216_run8Rows.map Grid.ofRows
private theorem box17503_1_gram216_run8_eq : (box17503_1_gram216_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a1a2517251a941215075a8)) = box17503_1_gram216_run8 := by decide +kernel

private def box17503_1_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram216_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_1_gram216_run16 : Option (Grid 11) := box17503_1_gram216_run16Rows.map Grid.ofRows
private theorem box17503_1_gram216_run16_eq : (box17503_1_gram216_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_1_gram216_run16 := by decide +kernel

private theorem box17503_1_gram216_run : box17503_1_gram215_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a1a2517251a941215075a851a850a8918487a384a1a381a0818031) = box17503_1_gram216_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a1a2517251a941215075a851a850a8918487a384a1a381a0818031 box17503_1_gram216_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a1a2517251a941215075a8 box17503_1_gram216_run8_eq (box17503_1_gram216_run16_eq))

def box17503_1_gram216 : Tree 11 := .close 17 0xa21021a9927697a1a2517251a941215075a851a850a8918487a384a1a381a0818031
private theorem box17503_1_gram216_checked : box17503_1_gram216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram215_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram216_run (by decide +kernel)

private def box17503_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram215_right.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a0818031))).map Grid.toRows)
private def box17503_1_gram217_run0 : Option (Grid 11) := box17503_1_gram217_run0Rows.map Grid.ofRows
private theorem box17503_1_gram217_run0_eq : (box17503_1_gram215_right.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a0818031)) = box17503_1_gram217_run0 := by decide +kernel

private def box17503_1_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram217_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a8))).map Grid.toRows)
private def box17503_1_gram217_run8 : Option (Grid 11) := box17503_1_gram217_run8Rows.map Grid.ofRows
private theorem box17503_1_gram217_run8_eq : (box17503_1_gram217_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a8)) = box17503_1_gram217_run8 := by decide +kernel

private def box17503_1_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram217_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a1))).map Grid.toRows)
private def box17503_1_gram217_run16 : Option (Grid 11) := box17503_1_gram217_run16Rows.map Grid.ofRows
private theorem box17503_1_gram217_run16_eq : (box17503_1_gram217_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a1)) = box17503_1_gram217_run16 := by decide +kernel

private def box17503_1_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram217_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251))).map Grid.toRows)
private def box17503_1_gram217_run24 : Option (Grid 11) := box17503_1_gram217_run24Rows.map Grid.ofRows
private theorem box17503_1_gram217_run24_eq : (box17503_1_gram217_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a98591a4954397a154a1a2517251)) = box17503_1_gram217_run24 := by decide +kernel

private def box17503_1_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram217_run24.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_1_gram217_run32 : Option (Grid 11) := box17503_1_gram217_run32Rows.map Grid.ofRows
private theorem box17503_1_gram217_run32_eq : (box17503_1_gram217_run24.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_1_gram217_run32 := by decide +kernel

private theorem box17503_1_gram217_run : box17503_1_gram215_right.bind (run row17503Orientation.signs 34 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a0818031) = box17503_1_gram217_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a0818031 box17503_1_gram217_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a8 box17503_1_gram217_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a1 box17503_1_gram217_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a98591a4954397a154a1a2517251 box17503_1_gram217_run24_eq (box17503_1_gram217_run32_eq))))

def box17503_1_gram217 : Tree 11 := .close 34 0xa21021a99276a98591a4954397a154a1a2517251a94121a091a851a85198a985954375a154a193814381a081a0414031512053a891a851a850a884a1a3814381a0818031
private theorem box17503_1_gram217_checked : box17503_1_gram217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram215_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram217_run (by decide +kernel)

def box17503_1_gram215 : Tree 11 := .split 9 0xa0414031504354a1438153a891a8a28584a1 1 8 (182548527105476) box17503_1_gram216 box17503_1_gram217
private theorem box17503_1_gram215_checked : box17503_1_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram214_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram215_run box17503_1_gram215_left_eq box17503_1_gram215_right_eq box17503_1_gram216_checked box17503_1_gram217_checked

private def box17503_1_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_1_gram218_run0 : Option (Grid 11) := box17503_1_gram218_run0Rows.map Grid.ofRows
private theorem box17503_1_gram218_run0_eq : (box17503_1_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_1_gram218_run0 := by decide +kernel

private theorem box17503_1_gram218_run : box17503_1_gram214_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_1_gram218_run0 :=
  box17503_1_gram218_run0_eq

private def box17503_1_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram218_run0 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram218_left : Option (Grid 11) := box17503_1_gram218_leftRows.map Grid.ofRows
private theorem box17503_1_gram218_left_eq : splitChild? row17503Orientation.signs box17503_1_gram218_run0 0 0 1 8 (182548527105476) false = box17503_1_gram218_left := by decide +kernel

private def box17503_1_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram218_run0 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram218_right : Option (Grid 11) := box17503_1_gram218_rightRows.map Grid.ofRows
private theorem box17503_1_gram218_right_eq : splitChild? row17503Orientation.signs box17503_1_gram218_run0 0 0 1 8 (182548527105476) true = box17503_1_gram218_right := by decide +kernel

private def box17503_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram218_left.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a850a89384918487a384a1a3814381a081))).map Grid.toRows)
private def box17503_1_gram219_run0 : Option (Grid 11) := box17503_1_gram219_run0Rows.map Grid.ofRows
private theorem box17503_1_gram219_run0_eq : (box17503_1_gram218_left.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a850a89384918487a384a1a3814381a081)) = box17503_1_gram219_run0 := by decide +kernel

private def box17503_1_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram219_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a8))).map Grid.toRows)
private def box17503_1_gram219_run8 : Option (Grid 11) := box17503_1_gram219_run8Rows.map Grid.ofRows
private theorem box17503_1_gram219_run8_eq : (box17503_1_gram219_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a8)) = box17503_1_gram219_run8 := by decide +kernel

private def box17503_1_gram219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram219_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a1))).map Grid.toRows)
private def box17503_1_gram219_run16 : Option (Grid 11) := box17503_1_gram219_run16Rows.map Grid.ofRows
private theorem box17503_1_gram219_run16_eq : (box17503_1_gram219_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276978571a4954387a175a154a192a1)) = box17503_1_gram219_run16 := by decide +kernel

private def box17503_1_gram219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram219_run16.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_1_gram219_run24 : Option (Grid 11) := box17503_1_gram219_run24Rows.map Grid.ofRows
private theorem box17503_1_gram219_run24_eq : (box17503_1_gram219_run16.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_1_gram219_run24 := by decide +kernel

private theorem box17503_1_gram219_run : box17503_1_gram218_left.bind (run row17503Orientation.signs 27 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a850a89384918487a384a1a3814381a081) = box17503_1_gram219_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a850a89384918487a384a1a3814381a081 box17503_1_gram219_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a8 box17503_1_gram219_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276978571a4954387a175a154a192a1 box17503_1_gram219_run16_eq (box17503_1_gram219_run24_eq)))

def box17503_1_gram219 : Tree 11 := .close 27 0x21a7219772969276978571a4954387a175a154a192a172a1a98174814381a251215053a851a850a89384918487a384a1a3814381a081
private theorem box17503_1_gram219_checked : box17503_1_gram219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram218_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram219_run (by decide +kernel)

private def box17503_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram218_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215053a891a851a850a89384918484a1a0818031))).map Grid.toRows)
private def box17503_1_gram220_run0 : Option (Grid 11) := box17503_1_gram220_run0Rows.map Grid.ofRows
private theorem box17503_1_gram220_run0_eq : (box17503_1_gram218_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215053a891a851a850a89384918484a1a0818031)) = box17503_1_gram220_run0 := by decide +kernel

private def box17503_1_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram220_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215053a8))).map Grid.toRows)
private def box17503_1_gram220_run8 : Option (Grid 11) := box17503_1_gram220_run8Rows.map Grid.ofRows
private theorem box17503_1_gram220_run8_eq : (box17503_1_gram220_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a985954397a154a172a14381a251a941215053a8)) = box17503_1_gram220_run8 := by decide +kernel

private def box17503_1_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram220_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543))).map Grid.toRows)
private def box17503_1_gram220_run16 : Option (Grid 11) := box17503_1_gram220_run16Rows.map Grid.ofRows
private theorem box17503_1_gram220_run16_eq : (box17503_1_gram220_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a9859543)) = box17503_1_gram220_run16 := by decide +kernel

private theorem box17503_1_gram220_run : box17503_1_gram218_right.bind (run row17503Orientation.signs 22 0x8051512021a99276a985954397a154a172a14381a251a941215053a891a851a850a89384918484a1a0818031) = box17503_1_gram220_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a985954397a154a172a14381a251a941215053a891a851a850a89384918484a1a0818031 box17503_1_gram220_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a985954397a154a172a14381a251a941215053a8 box17503_1_gram220_run8_eq (box17503_1_gram220_run16_eq))

def box17503_1_gram220 : Tree 11 := .close 22 0x8051512021a99276a985954397a154a172a14381a251a941215053a891a851a850a89384918484a1a0818031
private theorem box17503_1_gram220_checked : box17503_1_gram220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram218_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram220_run (by decide +kernel)

def box17503_1_gram218 : Tree 11 := .split 2 0xa083a381 1 8 (182548527105476) box17503_1_gram219 box17503_1_gram220
private theorem box17503_1_gram218_checked : box17503_1_gram218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram214_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram218_run box17503_1_gram218_left_eq box17503_1_gram218_right_eq box17503_1_gram219_checked box17503_1_gram220_checked

def box17503_1_gram214 : Tree 11 := .split 4 0x4031438191a451a4 8 10 (-104364364575780) box17503_1_gram215 box17503_1_gram218
private theorem box17503_1_gram214_checked : box17503_1_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram208_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram214_run box17503_1_gram214_left_eq box17503_1_gram214_right_eq box17503_1_gram215_checked box17503_1_gram218_checked

def box17503_1_gram208 : Tree 11 := .split 3 0x51a884318031 1 10 (78446336151048) box17503_1_gram209 box17503_1_gram214
private theorem box17503_1_gram208_checked : box17503_1_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram204_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram208_run box17503_1_gram208_left_eq box17503_1_gram208_right_eq box17503_1_gram209_checked box17503_1_gram214_checked

def box17503_1_gram204 : Tree 11 := .split 1 0x75a8 1 8 (170019590148610) box17503_1_gram205 box17503_1_gram208
private theorem box17503_1_gram204_checked : box17503_1_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram180_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram204_run box17503_1_gram204_left_eq box17503_1_gram204_right_eq box17503_1_gram205_checked box17503_1_gram208_checked

def box17503_1_gram180 : Tree 11 := .split 2 0x51a4a371 8 10 (-117323378788146) box17503_1_gram181 box17503_1_gram204
theorem box17503_1_gram180_checked : box17503_1_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram156_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram180_run box17503_1_gram180_left_eq box17503_1_gram180_right_eq box17503_1_gram181_checked box17503_1_gram204_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
