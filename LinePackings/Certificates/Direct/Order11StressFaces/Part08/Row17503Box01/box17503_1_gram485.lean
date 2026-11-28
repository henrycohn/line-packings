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
private def box17503_1_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram465_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_1_gram485_run0 : Option (Grid 11) := box17503_1_gram485_run0Rows.map Grid.ofRows
private theorem box17503_1_gram485_run0_eq : (box17503_1_gram465_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_1_gram485_run0 := by decide +kernel

private theorem box17503_1_gram485_run : box17503_1_gram465_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_1_gram485_run0 :=
  box17503_1_gram485_run0_eq

private def box17503_1_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram485_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram485_left : Option (Grid 11) := box17503_1_gram485_leftRows.map Grid.ofRows
private theorem box17503_1_gram485_left_eq : splitChild? row17503Orientation.signs box17503_1_gram485_run0 0 0 1 8 (170019590148610) false = box17503_1_gram485_left := by decide +kernel

private def box17503_1_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram485_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram485_right : Option (Grid 11) := box17503_1_gram485_rightRows.map Grid.ofRows
private theorem box17503_1_gram485_right_eq : splitChild? row17503Orientation.signs box17503_1_gram485_run0 0 0 1 8 (170019590148610) true = box17503_1_gram485_right := by decide +kernel

private def box17503_1_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram485_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram486_run0 : Option (Grid 11) := box17503_1_gram486_run0Rows.map Grid.ofRows
private theorem box17503_1_gram486_run0_eq : (box17503_1_gram485_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram486_run0 := by decide +kernel

private theorem box17503_1_gram486_run : box17503_1_gram485_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram486_run0 :=
  box17503_1_gram486_run0_eq

private def box17503_1_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram486_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram486_left : Option (Grid 11) := box17503_1_gram486_leftRows.map Grid.ofRows
private theorem box17503_1_gram486_left_eq : splitChild? row17503Orientation.signs box17503_1_gram486_run0 0 0 1 10 (104364364575780) false = box17503_1_gram486_left := by decide +kernel

private def box17503_1_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram486_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram486_right : Option (Grid 11) := box17503_1_gram486_rightRows.map Grid.ofRows
private theorem box17503_1_gram486_right_eq : splitChild? row17503Orientation.signs box17503_1_gram486_run0 0 0 1 10 (104364364575780) true = box17503_1_gram486_right := by decide +kernel

private def box17503_1_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram486_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371))).map Grid.toRows)
private def box17503_1_gram487_run0 : Option (Grid 11) := box17503_1_gram487_run0Rows.map Grid.ofRows
private theorem box17503_1_gram487_run0_eq : (box17503_1_gram486_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371)) = box17503_1_gram487_run0 := by decide +kernel

private theorem box17503_1_gram487_run : box17503_1_gram486_left.bind (run row17503Orientation.signs 5 0x54a1a03151a8a381a371) = box17503_1_gram487_run0 :=
  box17503_1_gram487_run0_eq

private def box17503_1_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram487_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram487_left : Option (Grid 11) := box17503_1_gram487_leftRows.map Grid.ofRows
private theorem box17503_1_gram487_left_eq : splitChild? row17503Orientation.signs box17503_1_gram487_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram487_left := by decide +kernel

private def box17503_1_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram487_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram487_right : Option (Grid 11) := box17503_1_gram487_rightRows.map Grid.ofRows
private theorem box17503_1_gram487_right_eq : splitChild? row17503Orientation.signs box17503_1_gram487_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram487_right := by decide +kernel

private theorem box17503_1_gram488_run : box17503_1_gram487_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram487_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram487_left

private def box17503_1_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram487_left 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram488_left : Option (Grid 11) := box17503_1_gram488_leftRows.map Grid.ofRows
private theorem box17503_1_gram488_left_eq : splitChild? row17503Orientation.signs box17503_1_gram487_left 0 0 1 8 (157490653191744) false = box17503_1_gram488_left := by decide +kernel

private def box17503_1_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram487_left 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram488_right : Option (Grid 11) := box17503_1_gram488_rightRows.map Grid.ofRows
private theorem box17503_1_gram488_right_eq : splitChild? row17503Orientation.signs box17503_1_gram487_left 0 0 1 8 (157490653191744) true = box17503_1_gram488_right := by decide +kernel

private def box17503_1_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram488_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram489_run0 : Option (Grid 11) := box17503_1_gram489_run0Rows.map Grid.ofRows
private theorem box17503_1_gram489_run0_eq : (box17503_1_gram488_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081)) = box17503_1_gram489_run0 := by decide +kernel

private def box17503_1_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram489_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_1_gram489_run8 : Option (Grid 11) := box17503_1_gram489_run8Rows.map Grid.ofRows
private theorem box17503_1_gram489_run8_eq : (box17503_1_gram489_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_1_gram489_run8 := by decide +kernel

private theorem box17503_1_gram489_run : box17503_1_gram488_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a981a251215051a850a8918484a1a081) = box17503_1_gram489_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a981a251215051a850a8918484a1a081 box17503_1_gram489_run0_eq (box17503_1_gram489_run8_eq)

def box17503_1_gram489 : Tree 11 := .close 12 0x927697a192a172a1a981a251215051a850a8918484a1a081
private theorem box17503_1_gram489_checked : box17503_1_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram488_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram489_run (by decide +kernel)

private def box17503_1_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram488_right.bind (run row17503Orientation.signs 8 0x512021a9927697a4a94374a172a1a981748193814381a251215091a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram490_run0 : Option (Grid 11) := box17503_1_gram490_run0Rows.map Grid.ofRows
private theorem box17503_1_gram490_run0_eq : (box17503_1_gram488_right.bind (run row17503Orientation.signs 8 0x512021a9927697a4a94374a172a1a981748193814381a251215091a851a850a8918487a384a1a381a0818031)) = box17503_1_gram490_run0 := by decide +kernel

private def box17503_1_gram490_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram490_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a4a94374a172a1a981748193814381a251215091a8))).map Grid.toRows)
private def box17503_1_gram490_run8 : Option (Grid 11) := box17503_1_gram490_run8Rows.map Grid.ofRows
private theorem box17503_1_gram490_run8_eq : (box17503_1_gram490_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a4a94374a172a1a981748193814381a251215091a8)) = box17503_1_gram490_run8 := by decide +kernel

private def box17503_1_gram490_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram490_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a4a94374a1))).map Grid.toRows)
private def box17503_1_gram490_run16 : Option (Grid 11) := box17503_1_gram490_run16Rows.map Grid.ofRows
private theorem box17503_1_gram490_run16_eq : (box17503_1_gram490_run8.bind (run row17503Orientation.signs 6 0x512021a9927697a4a94374a1)) = box17503_1_gram490_run16 := by decide +kernel

private theorem box17503_1_gram490_run : box17503_1_gram488_right.bind (run row17503Orientation.signs 22 0x512021a9927697a4a94374a172a1a981748193814381a251215091a851a850a8918487a384a1a381a0818031) = box17503_1_gram490_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x512021a9927697a4a94374a172a1a981748193814381a251215091a851a850a8918487a384a1a381a0818031 box17503_1_gram490_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a4a94374a172a1a981748193814381a251215091a8 box17503_1_gram490_run8_eq (box17503_1_gram490_run16_eq))

def box17503_1_gram490 : Tree 11 := .close 22 0x512021a9927697a4a94374a172a1a981748193814381a251215091a851a850a8918487a384a1a381a0818031
private theorem box17503_1_gram490_checked : box17503_1_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram488_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram490_run (by decide +kernel)

def box17503_1_gram488 : Tree 11 := .split 0 0x0 1 8 (157490653191744) box17503_1_gram489 box17503_1_gram490
private theorem box17503_1_gram488_checked : box17503_1_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram487_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram488_run box17503_1_gram488_left_eq box17503_1_gram488_right_eq box17503_1_gram489_checked box17503_1_gram490_checked

private def box17503_1_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram487_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451a25175a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram491_run0 : Option (Grid 11) := box17503_1_gram491_run0Rows.map Grid.ofRows
private theorem box17503_1_gram491_run0_eq : (box17503_1_gram487_right.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451a25175a851a8918487a384a1a381a081)) = box17503_1_gram491_run0 := by decide +kernel

private def box17503_1_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram491_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451))).map Grid.toRows)
private def box17503_1_gram491_run8 : Option (Grid 11) := box17503_1_gram491_run8Rows.map Grid.ofRows
private theorem box17503_1_gram491_run8_eq : (box17503_1_gram491_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451)) = box17503_1_gram491_run8 := by decide +kernel

private def box17503_1_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram491_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a974))).map Grid.toRows)
private def box17503_1_gram491_run16 : Option (Grid 11) := box17503_1_gram491_run16Rows.map Grid.ofRows
private theorem box17503_1_gram491_run16_eq : (box17503_1_gram491_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a285728597a4a974)) = box17503_1_gram491_run16 := by decide +kernel

private def box17503_1_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram491_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_1_gram491_run24 : Option (Grid 11) := box17503_1_gram491_run24Rows.map Grid.ofRows
private theorem box17503_1_gram491_run24_eq : (box17503_1_gram491_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_1_gram491_run24 := by decide +kernel

private theorem box17503_1_gram491_run : box17503_1_gram487_right.bind (run row17503Orientation.signs 25 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451a25175a851a8918487a384a1a381a081) = box17503_1_gram491_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451a25175a851a8918487a384a1a381a081 box17503_1_gram491_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451 box17503_1_gram491_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a950a89276a285728597a4a974 box17503_1_gram491_run16_eq (box17503_1_gram491_run24_eq)))

def box17503_1_gram491 : Tree 11 := .close 25 0x8051512021a950a89276a285728597a4a97475a174a182a097a471a487a174a17451a25175a851a8918487a384a1a381a081
private theorem box17503_1_gram491_checked : box17503_1_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram491_run (by decide +kernel)

def box17503_1_gram487 : Tree 11 := .split 5 0x54a1a03151a8a381a371 8 10 (-104364364575780) box17503_1_gram488 box17503_1_gram491
private theorem box17503_1_gram487_checked : box17503_1_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram486_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram487_run box17503_1_gram487_left_eq box17503_1_gram487_right_eq box17503_1_gram488_checked box17503_1_gram491_checked

private def box17503_1_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram486_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_1_gram492_run0 : Option (Grid 11) := box17503_1_gram492_run0Rows.map Grid.ofRows
private theorem box17503_1_gram492_run0_eq : (box17503_1_gram486_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_1_gram492_run0 := by decide +kernel

private theorem box17503_1_gram492_run : box17503_1_gram486_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_1_gram492_run0 :=
  box17503_1_gram492_run0_eq

private def box17503_1_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram492_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram492_left : Option (Grid 11) := box17503_1_gram492_leftRows.map Grid.ofRows
private theorem box17503_1_gram492_left_eq : splitChild? row17503Orientation.signs box17503_1_gram492_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram492_left := by decide +kernel

private def box17503_1_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram492_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram492_right : Option (Grid 11) := box17503_1_gram492_rightRows.map Grid.ofRows
private theorem box17503_1_gram492_right_eq : splitChild? row17503Orientation.signs box17503_1_gram492_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram492_right := by decide +kernel

private def box17503_1_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram492_left.bind (run row17503Orientation.signs 7 0x903154a19381a03191a851a8a381))).map Grid.toRows)
private def box17503_1_gram493_run0 : Option (Grid 11) := box17503_1_gram493_run0Rows.map Grid.ofRows
private theorem box17503_1_gram493_run0_eq : (box17503_1_gram492_left.bind (run row17503Orientation.signs 7 0x903154a19381a03191a851a8a381)) = box17503_1_gram493_run0 := by decide +kernel

private theorem box17503_1_gram493_run : box17503_1_gram492_left.bind (run row17503Orientation.signs 7 0x903154a19381a03191a851a8a381) = box17503_1_gram493_run0 :=
  box17503_1_gram493_run0_eq

private def box17503_1_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram493_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram493_left : Option (Grid 11) := box17503_1_gram493_leftRows.map Grid.ofRows
private theorem box17503_1_gram493_left_eq : splitChild? row17503Orientation.signs box17503_1_gram493_run0 0 0 1 8 (157490653191744) false = box17503_1_gram493_left := by decide +kernel

private def box17503_1_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram493_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram493_right : Option (Grid 11) := box17503_1_gram493_rightRows.map Grid.ofRows
private theorem box17503_1_gram493_right_eq : splitChild? row17503Orientation.signs box17503_1_gram493_run0 0 0 1 8 (157490653191744) true = box17503_1_gram493_right := by decide +kernel

private def box17503_1_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram493_left.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a387a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_1_gram494_run0 : Option (Grid 11) := box17503_1_gram494_run0Rows.map Grid.ofRows
private theorem box17503_1_gram494_run0_eq : (box17503_1_gram493_left.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a387a184a190a140a1a981a381a0818031)) = box17503_1_gram494_run0 := by decide +kernel

private def box17503_1_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram494_run0.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a3))).map Grid.toRows)
private def box17503_1_gram494_run8 : Option (Grid 11) := box17503_1_gram494_run8Rows.map Grid.ofRows
private theorem box17503_1_gram494_run8_eq : (box17503_1_gram494_run0.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a3)) = box17503_1_gram494_run8 := by decide +kernel

private def box17503_1_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram494_run8.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980))).map Grid.toRows)
private def box17503_1_gram494_run16 : Option (Grid 11) := box17503_1_gram494_run16Rows.map Grid.ofRows
private theorem box17503_1_gram494_run16_eq : (box17503_1_gram494_run8.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980)) = box17503_1_gram494_run16 := by decide +kernel

private def box17503_1_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram494_run16.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a1))).map Grid.toRows)
private def box17503_1_gram494_run24 : Option (Grid 11) := box17503_1_gram494_run24Rows.map Grid.ofRows
private theorem box17503_1_gram494_run24_eq : (box17503_1_gram494_run16.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a1)) = box17503_1_gram494_run24 := by decide +kernel

private def box17503_1_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram494_run24.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5))).map Grid.toRows)
private def box17503_1_gram494_run32 : Option (Grid 11) := box17503_1_gram494_run32Rows.map Grid.ofRows
private theorem box17503_1_gram494_run32_eq : (box17503_1_gram494_run24.bind (run row17503Orientation.signs 8 0x802182a0218082402130a210321021a932a84298927682a5)) = box17503_1_gram494_run32 := by decide +kernel

private def box17503_1_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram494_run32.bind (run row17503Orientation.signs 4 0x802182a021808240))).map Grid.toRows)
private def box17503_1_gram494_run40 : Option (Grid 11) := box17503_1_gram494_run40Rows.map Grid.ofRows
private theorem box17503_1_gram494_run40_eq : (box17503_1_gram494_run32.bind (run row17503Orientation.signs 4 0x802182a021808240)) = box17503_1_gram494_run40 := by decide +kernel

private theorem box17503_1_gram494_run : box17503_1_gram493_left.bind (run row17503Orientation.signs 44 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a387a184a190a140a1a981a381a0818031) = box17503_1_gram494_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a387a184a190a140a1a981a381a0818031 box17503_1_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a3 box17503_1_gram494_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980 box17503_1_gram494_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a1 box17503_1_gram494_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x802182a0218082402130a210321021a932a84298927682a5 box17503_1_gram494_run32_eq (box17503_1_gram494_run40_eq)))))

def box17503_1_gram494 : Tree 11 := .close 44 0x802182a0218082402130a210321021a932a84298927682a5a98597a4a943954374a154a192a142a17481938143814081a25172514251a980215075a853a851a850a89184908487a387a184a190a140a1a981a381a0818031
private theorem box17503_1_gram494_checked : box17503_1_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram493_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram494_run (by decide +kernel)

private def box17503_1_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram493_right.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a387a184a190a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_1_gram495_run0 : Option (Grid 11) := box17503_1_gram495_run0Rows.map Grid.ofRows
private theorem box17503_1_gram495_run0_eq : (box17503_1_gram493_right.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a387a184a190a140a1a981a381a0818031)) = box17503_1_gram495_run0 := by decide +kernel

private def box17503_1_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram495_run0.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a3))).map Grid.toRows)
private def box17503_1_gram495_run8 : Option (Grid 11) := box17503_1_gram495_run8Rows.map Grid.ofRows
private theorem box17503_1_gram495_run8_eq : (box17503_1_gram495_run0.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a3)) = box17503_1_gram495_run8 := by decide +kernel

private def box17503_1_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram495_run8.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251))).map Grid.toRows)
private def box17503_1_gram495_run16 : Option (Grid 11) := box17503_1_gram495_run16Rows.map Grid.ofRows
private theorem box17503_1_gram495_run16_eq : (box17503_1_gram495_run8.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251)) = box17503_1_gram495_run16 := by decide +kernel

private def box17503_1_gram495_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram495_run16.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a2517251))).map Grid.toRows)
private def box17503_1_gram495_run24 : Option (Grid 11) := box17503_1_gram495_run24Rows.map Grid.ofRows
private theorem box17503_1_gram495_run24_eq : (box17503_1_gram495_run16.bind (run row17503Orientation.signs 8 0x9073709290729762905292a170a193819081a2517251)) = box17503_1_gram495_run24 := by decide +kernel

private def box17503_1_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram495_run24.bind (run row17503Orientation.signs 3 0x907370929072))).map Grid.toRows)
private def box17503_1_gram495_run32 : Option (Grid 11) := box17503_1_gram495_run32Rows.map Grid.ofRows
private theorem box17503_1_gram495_run32_eq : (box17503_1_gram495_run24.bind (run row17503Orientation.signs 3 0x907370929072)) = box17503_1_gram495_run32 := by decide +kernel

private theorem box17503_1_gram495_run : box17503_1_gram493_right.bind (run row17503Orientation.signs 35 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a387a184a190a140a1a981a381a0818031) = box17503_1_gram495_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a387a184a190a140a1a981a381a0818031 box17503_1_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a3 box17503_1_gram495_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251 box17503_1_gram495_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9073709290729762905292a170a193819081a2517251 box17503_1_gram495_run24_eq (box17503_1_gram495_run32_eq))))

def box17503_1_gram495 : Tree 11 := .close 35 0x9073709290729762905292a170a193819081a251725121a07296927697a175a192a1a2517251a941215075a891a851a850a8908487a387a184a190a140a1a981a381a0818031
private theorem box17503_1_gram495_checked : box17503_1_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram493_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram495_run (by decide +kernel)

def box17503_1_gram493 : Tree 11 := .split 7 0x903154a19381a03191a851a8a381 1 8 (157490653191744) box17503_1_gram494 box17503_1_gram495
private theorem box17503_1_gram493_checked : box17503_1_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram492_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram493_run box17503_1_gram493_left_eq box17503_1_gram493_right_eq box17503_1_gram494_checked box17503_1_gram495_checked

private def box17503_1_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram492_right.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381a081a251a03153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram496_run0 : Option (Grid 11) := box17503_1_gram496_run0Rows.map Grid.ofRows
private theorem box17503_1_gram496_run0_eq : (box17503_1_gram492_right.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381a081a251a03153a891a851a884a1a381)) = box17503_1_gram496_run0 := by decide +kernel

private def box17503_1_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram496_run0.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381))).map Grid.toRows)
private def box17503_1_gram496_run8 : Option (Grid 11) := box17503_1_gram496_run8Rows.map Grid.ofRows
private theorem box17503_1_gram496_run8_eq : (box17503_1_gram496_run0.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381)) = box17503_1_gram496_run8 := by decide +kernel

private def box17503_1_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram496_run8.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a1))).map Grid.toRows)
private def box17503_1_gram496_run16 : Option (Grid 11) := box17503_1_gram496_run16Rows.map Grid.ofRows
private theorem box17503_1_gram496_run16_eq : (box17503_1_gram496_run8.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a1)) = box17503_1_gram496_run16 := by decide +kernel

private def box17503_1_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram496_run16.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251))).map Grid.toRows)
private def box17503_1_gram496_run24 : Option (Grid 11) := box17503_1_gram496_run24Rows.map Grid.ofRows
private theorem box17503_1_gram496_run24_eq : (box17503_1_gram496_run16.bind (run row17503Orientation.signs 8 0x91839342321021a942969276a2859285a974954342a1978172514251)) = box17503_1_gram496_run24 := by decide +kernel

private def box17503_1_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram496_run24.bind (run row17503Orientation.signs 6 0x91839342321021a942969276))).map Grid.toRows)
private def box17503_1_gram496_run32 : Option (Grid 11) := box17503_1_gram496_run32Rows.map Grid.ofRows
private theorem box17503_1_gram496_run32_eq : (box17503_1_gram496_run24.bind (run row17503Orientation.signs 6 0x91839342321021a942969276)) = box17503_1_gram496_run32 := by decide +kernel

private theorem box17503_1_gram496_run : box17503_1_gram492_right.bind (run row17503Orientation.signs 38 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381a081a251a03153a891a851a884a1a381) = box17503_1_gram496_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381a081a251a03153a891a851a884a1a381 box17503_1_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381 box17503_1_gram496_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a1 box17503_1_gram496_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x91839342321021a942969276a2859285a974954342a1978172514251 box17503_1_gram496_run24_eq (box17503_1_gram496_run32_eq))))

def box17503_1_gram496 : Tree 11 := .close 38 0x91839342321021a942969276a2859285a974954342a1978172514251873182a021a064a7a28587a175a174a182a087a571a4745375a154a193814381a081a251a03153a891a851a884a1a381
private theorem box17503_1_gram496_checked : box17503_1_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram496_run (by decide +kernel)

def box17503_1_gram492 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-104364364575780) box17503_1_gram493 box17503_1_gram496
private theorem box17503_1_gram492_checked : box17503_1_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram486_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram492_run box17503_1_gram492_left_eq box17503_1_gram492_right_eq box17503_1_gram493_checked box17503_1_gram496_checked

def box17503_1_gram486 : Tree 11 := .split 1 0x8031 1 10 (104364364575780) box17503_1_gram487 box17503_1_gram492
private theorem box17503_1_gram486_checked : box17503_1_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram485_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram486_run box17503_1_gram486_left_eq box17503_1_gram486_right_eq box17503_1_gram487_checked box17503_1_gram492_checked

private def box17503_1_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram485_right.bind (run row17503Orientation.signs 2 0x51988431))).map Grid.toRows)
private def box17503_1_gram497_run0 : Option (Grid 11) := box17503_1_gram497_run0Rows.map Grid.ofRows
private theorem box17503_1_gram497_run0_eq : (box17503_1_gram485_right.bind (run row17503Orientation.signs 2 0x51988431)) = box17503_1_gram497_run0 := by decide +kernel

private theorem box17503_1_gram497_run : box17503_1_gram485_right.bind (run row17503Orientation.signs 2 0x51988431) = box17503_1_gram497_run0 :=
  box17503_1_gram497_run0_eq

private def box17503_1_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram497_run0 0 0 1 10 (104364364575780) false).map Grid.toRows)
private def box17503_1_gram497_left : Option (Grid 11) := box17503_1_gram497_leftRows.map Grid.ofRows
private theorem box17503_1_gram497_left_eq : splitChild? row17503Orientation.signs box17503_1_gram497_run0 0 0 1 10 (104364364575780) false = box17503_1_gram497_left := by decide +kernel

private def box17503_1_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram497_run0 0 0 1 10 (104364364575780) true).map Grid.toRows)
private def box17503_1_gram497_right : Option (Grid 11) := box17503_1_gram497_rightRows.map Grid.ofRows
private theorem box17503_1_gram497_right_eq : splitChild? row17503Orientation.signs box17503_1_gram497_run0 0 0 1 10 (104364364575780) true = box17503_1_gram497_right := by decide +kernel

private def box17503_1_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram497_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371))).map Grid.toRows)
private def box17503_1_gram498_run0 : Option (Grid 11) := box17503_1_gram498_run0Rows.map Grid.ofRows
private theorem box17503_1_gram498_run0_eq : (box17503_1_gram497_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371)) = box17503_1_gram498_run0 := by decide +kernel

private theorem box17503_1_gram498_run : box17503_1_gram497_left.bind (run row17503Orientation.signs 8 0x745354a1438153a851a875a184a1a371) = box17503_1_gram498_run0 :=
  box17503_1_gram498_run0_eq

private def box17503_1_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram498_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram498_left : Option (Grid 11) := box17503_1_gram498_leftRows.map Grid.ofRows
private theorem box17503_1_gram498_left_eq : splitChild? row17503Orientation.signs box17503_1_gram498_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram498_left := by decide +kernel

private def box17503_1_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram498_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram498_right : Option (Grid 11) := box17503_1_gram498_rightRows.map Grid.ofRows
private theorem box17503_1_gram498_right_eq : splitChild? row17503Orientation.signs box17503_1_gram498_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram498_right := by decide +kernel

private def box17503_1_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram498_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a154a1745191a851a884a1))).map Grid.toRows)
private def box17503_1_gram499_run0 : Option (Grid 11) := box17503_1_gram499_run0Rows.map Grid.ofRows
private theorem box17503_1_gram499_run0_eq : (box17503_1_gram498_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a474a154a1745191a851a884a1)) = box17503_1_gram499_run0 := by decide +kernel

private def box17503_1_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram499_run0.bind (run row17503Orientation.signs 2 0x53a874a1))).map Grid.toRows)
private def box17503_1_gram499_run8 : Option (Grid 11) := box17503_1_gram499_run8Rows.map Grid.ofRows
private theorem box17503_1_gram499_run8_eq : (box17503_1_gram499_run0.bind (run row17503Orientation.signs 2 0x53a874a1)) = box17503_1_gram499_run8 := by decide +kernel

private theorem box17503_1_gram499_run : box17503_1_gram498_left.bind (run row17503Orientation.signs 10 0x53a874a1a37171a474a154a1745191a851a884a1) = box17503_1_gram499_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a874a1a37171a474a154a1745191a851a884a1 box17503_1_gram499_run0_eq (box17503_1_gram499_run8_eq)

private def box17503_1_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram499_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram499_left : Option (Grid 11) := box17503_1_gram499_leftRows.map Grid.ofRows
private theorem box17503_1_gram499_left_eq : splitChild? row17503Orientation.signs box17503_1_gram499_run8 0 0 1 8 (182548527105476) false = box17503_1_gram499_left := by decide +kernel

private def box17503_1_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram499_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram499_right : Option (Grid 11) := box17503_1_gram499_rightRows.map Grid.ofRows
private theorem box17503_1_gram499_right_eq : splitChild? row17503Orientation.signs box17503_1_gram499_run8 0 0 1 8 (182548527105476) true = box17503_1_gram499_right := by decide +kernel

private def box17503_1_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram499_left.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a851a85198a9859543a381938143818031))).map Grid.toRows)
private def box17503_1_gram500_run0 : Option (Grid 11) := box17503_1_gram500_run0Rows.map Grid.ofRows
private theorem box17503_1_gram500_run0_eq : (box17503_1_gram499_left.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a851a85198a9859543a381938143818031)) = box17503_1_gram500_run0 := by decide +kernel

private def box17503_1_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram500_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a8))).map Grid.toRows)
private def box17503_1_gram500_run8 : Option (Grid 11) := box17503_1_gram500_run8Rows.map Grid.ofRows
private theorem box17503_1_gram500_run8_eq : (box17503_1_gram500_run0.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a8)) = box17503_1_gram500_run8 := by decide +kernel

private def box17503_1_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram500_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a1))).map Grid.toRows)
private def box17503_1_gram500_run16 : Option (Grid 11) := box17503_1_gram500_run16Rows.map Grid.ofRows
private theorem box17503_1_gram500_run16_eq : (box17503_1_gram500_run8.bind (run row17503Orientation.signs 8 0x5031502121a05120a21021a950a89276a98597a491a4954354a1)) = box17503_1_gram500_run16 := by decide +kernel

private def box17503_1_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram500_run16.bind (run row17503Orientation.signs 5 0x5031502121a05120a210))).map Grid.toRows)
private def box17503_1_gram500_run24 : Option (Grid 11) := box17503_1_gram500_run24Rows.map Grid.ofRows
private theorem box17503_1_gram500_run24_eq : (box17503_1_gram500_run16.bind (run row17503Orientation.signs 5 0x5031502121a05120a210)) = box17503_1_gram500_run24 := by decide +kernel

private theorem box17503_1_gram500_run : box17503_1_gram499_left.bind (run row17503Orientation.signs 29 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a851a85198a9859543a381938143818031) = box17503_1_gram500_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a851a85198a9859543a381938143818031 box17503_1_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a8 box17503_1_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x5031502121a05120a21021a950a89276a98597a491a4954354a1 box17503_1_gram500_run16_eq (box17503_1_gram500_run24_eq)))

def box17503_1_gram500 : Tree 11 := .close 29 0x5031502121a05120a21021a950a89276a98597a491a4954354a192a1a081a2517251a941a03153a891a851a85198a9859543a381938143818031
private theorem box17503_1_gram500_checked : box17503_1_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram499_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram500_run (by decide +kernel)

private def box17503_1_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram499_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a9859543504387a193814381a08184318031))).map Grid.toRows)
private def box17503_1_gram501_run0 : Option (Grid 11) := box17503_1_gram501_run0Rows.map Grid.ofRows
private theorem box17503_1_gram501_run0_eq : (box17503_1_gram499_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a9859543504387a193814381a08184318031)) = box17503_1_gram501_run0 := by decide +kernel

private def box17503_1_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram501_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a985))).map Grid.toRows)
private def box17503_1_gram501_run8 : Option (Grid 11) := box17503_1_gram501_run8Rows.map Grid.ofRows
private theorem box17503_1_gram501_run8_eq : (box17503_1_gram501_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a985)) = box17503_1_gram501_run8 := by decide +kernel

private def box17503_1_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram501_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a49543))).map Grid.toRows)
private def box17503_1_gram501_run16 : Option (Grid 11) := box17503_1_gram501_run16Rows.map Grid.ofRows
private theorem box17503_1_gram501_run16_eq : (box17503_1_gram501_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a49543)) = box17503_1_gram501_run16 := by decide +kernel

private def box17503_1_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram501_run16.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251))).map Grid.toRows)
private def box17503_1_gram501_run24 : Option (Grid 11) := box17503_1_gram501_run24Rows.map Grid.ofRows
private theorem box17503_1_gram501_run24_eq : (box17503_1_gram501_run16.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829597a491a475a192a1a2517251)) = box17503_1_gram501_run24 := by decide +kernel

private def box17503_1_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram501_run24.bind (run row17503Orientation.signs 5 0x21a72197a28772969276))).map Grid.toRows)
private def box17503_1_gram501_run32 : Option (Grid 11) := box17503_1_gram501_run32Rows.map Grid.ofRows
private theorem box17503_1_gram501_run32_eq : (box17503_1_gram501_run24.bind (run row17503Orientation.signs 5 0x21a72197a28772969276)) = box17503_1_gram501_run32 := by decide +kernel

private theorem box17503_1_gram501_run : box17503_1_gram499_right.bind (run row17503Orientation.signs 37 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a9859543504387a193814381a08184318031) = box17503_1_gram501_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a9859543504387a193814381a08184318031 box17503_1_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a985 box17503_1_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a49543 box17503_1_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a72197a2877296927687a5829597a491a475a192a1a2517251 box17503_1_gram501_run24_eq (box17503_1_gram501_run32_eq))))

def box17503_1_gram501 : Tree 11 := .close 37 0x21a72197a2877296927687a5829597a491a475a192a1a2517251a941215095a850a85198a98591a4954354a19381a941a041403191a851a8a9859543504387a193814381a08184318031
private theorem box17503_1_gram501_checked : box17503_1_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram499_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram501_run (by decide +kernel)

def box17503_1_gram499 : Tree 11 := .split 10 0x53a874a1a37171a474a154a1745191a851a884a1 1 8 (182548527105476) box17503_1_gram500 box17503_1_gram501
private theorem box17503_1_gram499_checked : box17503_1_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram499_run box17503_1_gram499_left_eq box17503_1_gram499_right_eq box17503_1_gram500_checked box17503_1_gram501_checked

private def box17503_1_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram498_right.bind (run row17503Orientation.signs 8 0x87a1a041403164a771a474a14381745191a851a884a1))).map Grid.toRows)
private def box17503_1_gram502_run0 : Option (Grid 11) := box17503_1_gram502_run0Rows.map Grid.ofRows
private theorem box17503_1_gram502_run0_eq : (box17503_1_gram498_right.bind (run row17503Orientation.signs 8 0x87a1a041403164a771a474a14381745191a851a884a1)) = box17503_1_gram502_run0 := by decide +kernel

private def box17503_1_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram502_run0.bind (run row17503Orientation.signs 3 0x87a1a0414031))).map Grid.toRows)
private def box17503_1_gram502_run8 : Option (Grid 11) := box17503_1_gram502_run8Rows.map Grid.ofRows
private theorem box17503_1_gram502_run8_eq : (box17503_1_gram502_run0.bind (run row17503Orientation.signs 3 0x87a1a0414031)) = box17503_1_gram502_run8 := by decide +kernel

private theorem box17503_1_gram502_run : box17503_1_gram498_right.bind (run row17503Orientation.signs 11 0x87a1a041403164a771a474a14381745191a851a884a1) = box17503_1_gram502_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a1a041403164a771a474a14381745191a851a884a1 box17503_1_gram502_run0_eq (box17503_1_gram502_run8_eq)

private def box17503_1_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram502_run8 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram502_left : Option (Grid 11) := box17503_1_gram502_leftRows.map Grid.ofRows
private theorem box17503_1_gram502_left_eq : splitChild? row17503Orientation.signs box17503_1_gram502_run8 0 0 1 8 (182548527105476) false = box17503_1_gram502_left := by decide +kernel

private def box17503_1_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram502_run8 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram502_right : Option (Grid 11) := box17503_1_gram502_rightRows.map Grid.ofRows
private theorem box17503_1_gram502_right_eq : splitChild? row17503Orientation.signs box17503_1_gram502_run8 0 0 1 8 (182548527105476) true = box17503_1_gram502_right := by decide +kernel

private def box17503_1_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram502_left.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram503_run0 : Option (Grid 11) := box17503_1_gram503_run0Rows.map Grid.ofRows
private theorem box17503_1_gram503_run0_eq : (box17503_1_gram502_left.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a851a850a8918487a384a1a381a0818031)) = box17503_1_gram503_run0 := by decide +kernel

private def box17503_1_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram503_run0.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a8))).map Grid.toRows)
private def box17503_1_gram503_run8 : Option (Grid 11) := box17503_1_gram503_run8Rows.map Grid.ofRows
private theorem box17503_1_gram503_run8_eq : (box17503_1_gram503_run0.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a8)) = box17503_1_gram503_run8 := by decide +kernel

private def box17503_1_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram503_run8.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381))).map Grid.toRows)
private def box17503_1_gram503_run16 : Option (Grid 11) := box17503_1_gram503_run16Rows.map Grid.ofRows
private theorem box17503_1_gram503_run16_eq : (box17503_1_gram503_run8.bind (run row17503Orientation.signs 8 0x42a7a2877296429692769785954375a154a192a193814381)) = box17503_1_gram503_run16 := by decide +kernel

private def box17503_1_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram503_run16.bind (run row17503Orientation.signs 4 0x42a7a28772964296))).map Grid.toRows)
private def box17503_1_gram503_run24 : Option (Grid 11) := box17503_1_gram503_run24Rows.map Grid.ofRows
private theorem box17503_1_gram503_run24_eq : (box17503_1_gram503_run16.bind (run row17503Orientation.signs 4 0x42a7a28772964296)) = box17503_1_gram503_run24 := by decide +kernel

private theorem box17503_1_gram503_run : box17503_1_gram502_left.bind (run row17503Orientation.signs 28 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a851a850a8918487a384a1a381a0818031) = box17503_1_gram503_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a851a850a8918487a384a1a381a0818031 box17503_1_gram503_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a8 box17503_1_gram503_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x42a7a2877296429692769785954375a154a192a193814381 box17503_1_gram503_run16_eq (box17503_1_gram503_run24_eq)))

def box17503_1_gram503 : Tree 11 := .close 28 0x42a7a2877296429692769785954375a154a192a193814381a25172514251a9418731215075a853a851a850a8918487a384a1a381a0818031
private theorem box17503_1_gram503_checked : box17503_1_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram502_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram503_run (by decide +kernel)

private def box17503_1_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram502_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a985954354a19381438153a891a851a884a1a381))).map Grid.toRows)
private def box17503_1_gram504_run0 : Option (Grid 11) := box17503_1_gram504_run0Rows.map Grid.ofRows
private theorem box17503_1_gram504_run0_eq : (box17503_1_gram502_right.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a985954354a19381438153a891a851a884a1a381)) = box17503_1_gram504_run0 := by decide +kernel

private def box17503_1_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram504_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a9859543))).map Grid.toRows)
private def box17503_1_gram504_run8 : Option (Grid 11) := box17503_1_gram504_run8Rows.map Grid.ofRows
private theorem box17503_1_gram504_run8_eq : (box17503_1_gram504_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a9859543)) = box17503_1_gram504_run8 := by decide +kernel

private def box17503_1_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram504_run8.bind (run row17503Orientation.signs 7 0xa21021a9927697a491a492a1a081))).map Grid.toRows)
private def box17503_1_gram504_run16 : Option (Grid 11) := box17503_1_gram504_run16Rows.map Grid.ofRows
private theorem box17503_1_gram504_run16_eq : (box17503_1_gram504_run8.bind (run row17503Orientation.signs 7 0xa21021a9927697a491a492a1a081)) = box17503_1_gram504_run16 := by decide +kernel

private theorem box17503_1_gram504_run : box17503_1_gram502_right.bind (run row17503Orientation.signs 23 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a985954354a19381438153a891a851a884a1a381) = box17503_1_gram504_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a985954354a19381438153a891a851a884a1a381 box17503_1_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a9859543 box17503_1_gram504_run8_eq (box17503_1_gram504_run16_eq))

def box17503_1_gram504 : Tree 11 := .close 23 0xa21021a9927697a491a492a1a081a2517251a94191a851a85198a985954354a19381438153a891a851a884a1a381
private theorem box17503_1_gram504_checked : box17503_1_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram502_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram504_run (by decide +kernel)

def box17503_1_gram502 : Tree 11 := .split 11 0x87a1a041403164a771a474a14381745191a851a884a1 1 8 (182548527105476) box17503_1_gram503 box17503_1_gram504
private theorem box17503_1_gram502_checked : box17503_1_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram502_run box17503_1_gram502_left_eq box17503_1_gram502_right_eq box17503_1_gram503_checked box17503_1_gram504_checked

def box17503_1_gram498 : Tree 11 := .split 8 0x745354a1438153a851a875a184a1a371 8 10 (-104364364575780) box17503_1_gram499 box17503_1_gram502
private theorem box17503_1_gram498_checked : box17503_1_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram497_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram498_run box17503_1_gram498_left_eq box17503_1_gram498_right_eq box17503_1_gram499_checked box17503_1_gram502_checked

private def box17503_1_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram497_right.bind (run row17503Orientation.signs 8 0x504353a874a1a37164a771a474a17451403175a154a1438151a891a451a484a1))).map Grid.toRows)
private def box17503_1_gram505_run0 : Option (Grid 11) := box17503_1_gram505_run0Rows.map Grid.ofRows
private theorem box17503_1_gram505_run0_eq : (box17503_1_gram497_right.bind (run row17503Orientation.signs 8 0x504353a874a1a37164a771a474a17451403175a154a1438151a891a451a484a1)) = box17503_1_gram505_run0 := by decide +kernel

private def box17503_1_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram505_run0.bind (run row17503Orientation.signs 8 0x504353a874a1a37164a771a474a17451))).map Grid.toRows)
private def box17503_1_gram505_run8 : Option (Grid 11) := box17503_1_gram505_run8Rows.map Grid.ofRows
private theorem box17503_1_gram505_run8_eq : (box17503_1_gram505_run0.bind (run row17503Orientation.signs 8 0x504353a874a1a37164a771a474a17451)) = box17503_1_gram505_run8 := by decide +kernel

private theorem box17503_1_gram505_run : box17503_1_gram497_right.bind (run row17503Orientation.signs 16 0x504353a874a1a37164a771a474a17451403175a154a1438151a891a451a484a1) = box17503_1_gram505_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x504353a874a1a37164a771a474a17451403175a154a1438151a891a451a484a1 box17503_1_gram505_run0_eq (box17503_1_gram505_run8_eq)

private def box17503_1_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram505_run8 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram505_left : Option (Grid 11) := box17503_1_gram505_leftRows.map Grid.ofRows
private theorem box17503_1_gram505_left_eq : splitChild? row17503Orientation.signs box17503_1_gram505_run8 0 0 8 10 (-104364364575780) false = box17503_1_gram505_left := by decide +kernel

private def box17503_1_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram505_run8 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram505_right : Option (Grid 11) := box17503_1_gram505_rightRows.map Grid.ofRows
private theorem box17503_1_gram505_right_eq : splitChild? row17503Orientation.signs box17503_1_gram505_run8 0 0 8 10 (-104364364575780) true = box17503_1_gram505_right := by decide +kernel

private def box17503_1_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram505_left.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a193814381a94153a891a851a8a28584a1))).map Grid.toRows)
private def box17503_1_gram506_run0 : Option (Grid 11) := box17503_1_gram506_run0Rows.map Grid.ofRows
private theorem box17503_1_gram506_run0_eq : (box17503_1_gram505_left.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a193814381a94153a891a851a8a28584a1)) = box17503_1_gram506_run0 := by decide +kernel

private def box17503_1_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram506_run0.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a1))).map Grid.toRows)
private def box17503_1_gram506_run8 : Option (Grid 11) := box17503_1_gram506_run8Rows.map Grid.ofRows
private theorem box17503_1_gram506_run8_eq : (box17503_1_gram506_run0.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a1)) = box17503_1_gram506_run8 := by decide +kernel

private def box17503_1_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram506_run8.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a4))).map Grid.toRows)
private def box17503_1_gram506_run16 : Option (Grid 11) := box17503_1_gram506_run16Rows.map Grid.ofRows
private theorem box17503_1_gram506_run16_eq : (box17503_1_gram506_run8.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a4)) = box17503_1_gram506_run16 := by decide +kernel

private def box17503_1_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram506_run16.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271))).map Grid.toRows)
private def box17503_1_gram506_run24 : Option (Grid 11) := box17503_1_gram506_run24Rows.map Grid.ofRows
private theorem box17503_1_gram506_run24_eq : (box17503_1_gram506_run16.bind (run row17503Orientation.signs 8 0x219821a7a2877296927682a587a397a192a1a391a271)) = box17503_1_gram506_run24 := by decide +kernel

private def box17503_1_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram506_run24.bind (run row17503Orientation.signs 3 0x219821a7a287))).map Grid.toRows)
private def box17503_1_gram506_run32 : Option (Grid 11) := box17503_1_gram506_run32Rows.map Grid.ofRows
private theorem box17503_1_gram506_run32_eq : (box17503_1_gram506_run24.bind (run row17503Orientation.signs 3 0x219821a7a287)) = box17503_1_gram506_run32 := by decide +kernel

private theorem box17503_1_gram506_run : box17503_1_gram505_left.bind (run row17503Orientation.signs 35 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a193814381a94153a891a851a8a28584a1) = box17503_1_gram506_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a193814381a94153a891a851a8a28584a1 box17503_1_gram506_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a1 box17503_1_gram506_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a4 box17503_1_gram506_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x219821a7a2877296927682a587a397a192a1a391a271 box17503_1_gram506_run24_eq (box17503_1_gram506_run32_eq))))

def box17503_1_gram506 : Tree 11 := .close 35 0x219821a7a2877296927682a587a397a192a1a391a271a2517251a94191a851987296a98597a491a492a1a94195a891a8a985954354a193814381a94153a891a851a8a28584a1
private theorem box17503_1_gram506_checked : box17503_1_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram505_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram506_run (by decide +kernel)

private def box17503_1_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram505_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_1_gram507_run0 : Option (Grid 11) := box17503_1_gram507_run0Rows.map Grid.ofRows
private theorem box17503_1_gram507_run0_eq : (box17503_1_gram505_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_1_gram507_run0 := by decide +kernel

private theorem box17503_1_gram507_run : box17503_1_gram505_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_1_gram507_run0 :=
  box17503_1_gram507_run0_eq

private def box17503_1_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram507_run0 0 0 1 8 (182548527105476) false).map Grid.toRows)
private def box17503_1_gram507_left : Option (Grid 11) := box17503_1_gram507_leftRows.map Grid.ofRows
private theorem box17503_1_gram507_left_eq : splitChild? row17503Orientation.signs box17503_1_gram507_run0 0 0 1 8 (182548527105476) false = box17503_1_gram507_left := by decide +kernel

private def box17503_1_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram507_run0 0 0 1 8 (182548527105476) true).map Grid.toRows)
private def box17503_1_gram507_right : Option (Grid 11) := box17503_1_gram507_rightRows.map Grid.ofRows
private theorem box17503_1_gram507_right_eq : splitChild? row17503Orientation.signs box17503_1_gram507_run0 0 0 1 8 (182548527105476) true = box17503_1_gram507_right := by decide +kernel

private def box17503_1_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram507_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a081a2517251a941a03191a851a8a9859543a38193814381))).map Grid.toRows)
private def box17503_1_gram508_run0 : Option (Grid 11) := box17503_1_gram508_run0Rows.map Grid.ofRows
private theorem box17503_1_gram508_run0_eq : (box17503_1_gram507_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a081a2517251a941a03191a851a8a9859543a38193814381)) = box17503_1_gram508_run0 := by decide +kernel

private def box17503_1_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram508_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a081a2517251a941))).map Grid.toRows)
private def box17503_1_gram508_run8 : Option (Grid 11) := box17503_1_gram508_run8Rows.map Grid.ofRows
private theorem box17503_1_gram508_run8_eq : (box17503_1_gram508_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a491a4a081a2517251a941)) = box17503_1_gram508_run8 := by decide +kernel

private def box17503_1_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram508_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_1_gram508_run16 : Option (Grid 11) := box17503_1_gram508_run16Rows.map Grid.ofRows
private theorem box17503_1_gram508_run16_eq : (box17503_1_gram508_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_1_gram508_run16 := by decide +kernel

private theorem box17503_1_gram508_run : box17503_1_gram507_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a491a4a081a2517251a941a03191a851a8a9859543a38193814381) = box17503_1_gram508_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a491a4a081a2517251a941a03191a851a8a9859543a38193814381 box17503_1_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a491a4a081a2517251a941 box17503_1_gram508_run8_eq (box17503_1_gram508_run16_eq))

def box17503_1_gram508 : Tree 11 := .close 17 0xa21021a9927697a491a4a081a2517251a941a03191a851a8a9859543a38193814381
private theorem box17503_1_gram508_checked : box17503_1_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram507_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram508_run (by decide +kernel)

private def box17503_1_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram507_right.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8a9859543a38193814381a08184318031))).map Grid.toRows)
private def box17503_1_gram509_run0 : Option (Grid 11) := box17503_1_gram509_run0Rows.map Grid.ofRows
private theorem box17503_1_gram509_run0_eq : (box17503_1_gram507_right.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8a9859543a38193814381a08184318031)) = box17503_1_gram509_run0 := by decide +kernel

private def box17503_1_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram509_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8))).map Grid.toRows)
private def box17503_1_gram509_run8 : Option (Grid 11) := box17503_1_gram509_run8Rows.map Grid.ofRows
private theorem box17503_1_gram509_run8_eq : (box17503_1_gram509_run0.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8)) = box17503_1_gram509_run8 := by decide +kernel

private def box17503_1_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram509_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a46194))).map Grid.toRows)
private def box17503_1_gram509_run16 : Option (Grid 11) := box17503_1_gram509_run16Rows.map Grid.ofRows
private theorem box17503_1_gram509_run16_eq : (box17503_1_gram509_run8.bind (run row17503Orientation.signs 8 0x9062605292a160a1a67165719031612061a9a697a98597a491a46194)) = box17503_1_gram509_run16 := by decide +kernel

private def box17503_1_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram509_run16.bind (run row17503Orientation.signs 6 0x9062605292a160a1a6716571))).map Grid.toRows)
private def box17503_1_gram509_run24 : Option (Grid 11) := box17503_1_gram509_run24Rows.map Grid.ofRows
private theorem box17503_1_gram509_run24_eq : (box17503_1_gram509_run16.bind (run row17503Orientation.signs 6 0x9062605292a160a1a6716571)) = box17503_1_gram509_run24 := by decide +kernel

private theorem box17503_1_gram509_run : box17503_1_gram507_right.bind (run row17503Orientation.signs 30 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8a9859543a38193814381a08184318031) = box17503_1_gram509_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8a9859543a38193814381a08184318031 box17503_1_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8 box17503_1_gram509_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9062605292a160a1a67165719031612061a9a697a98597a491a46194 box17503_1_gram509_run16_eq (box17503_1_gram509_run24_eq)))

def box17503_1_gram509 : Tree 11 := .close 30 0x9062605292a160a1a67165719031612061a9a697a98597a491a4619495436052a941215053a891a851a850a8a9859543a38193814381a08184318031
private theorem box17503_1_gram509_checked : box17503_1_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram507_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram509_run (by decide +kernel)

def box17503_1_gram507 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (182548527105476) box17503_1_gram508 box17503_1_gram509
private theorem box17503_1_gram507_checked : box17503_1_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram505_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram507_run box17503_1_gram507_left_eq box17503_1_gram507_right_eq box17503_1_gram508_checked box17503_1_gram509_checked

def box17503_1_gram505 : Tree 11 := .split 16 0x504353a874a1a37164a771a474a17451403175a154a1438151a891a451a484a1 8 10 (-104364364575780) box17503_1_gram506 box17503_1_gram507
private theorem box17503_1_gram505_checked : box17503_1_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram497_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram505_run box17503_1_gram505_left_eq box17503_1_gram505_right_eq box17503_1_gram506_checked box17503_1_gram507_checked

def box17503_1_gram497 : Tree 11 := .split 2 0x51988431 1 10 (104364364575780) box17503_1_gram498 box17503_1_gram505
private theorem box17503_1_gram497_checked : box17503_1_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram485_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram497_run box17503_1_gram497_left_eq box17503_1_gram497_right_eq box17503_1_gram498_checked box17503_1_gram505_checked

def box17503_1_gram485 : Tree 11 := .split 1 0x75a8 1 8 (170019590148610) box17503_1_gram486 box17503_1_gram497
theorem box17503_1_gram485_checked : box17503_1_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram465_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram485_run box17503_1_gram485_left_eq box17503_1_gram485_right_eq box17503_1_gram486_checked box17503_1_gram497_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
