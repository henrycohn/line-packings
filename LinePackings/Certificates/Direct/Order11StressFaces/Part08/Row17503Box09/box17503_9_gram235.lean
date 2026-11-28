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
private theorem box17503_9_gram235_run : box17503_9_gram234_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram234_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram234_left

private def box17503_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram234_left 0 0 1 10 (72774703502950) false).map Grid.toRows)
private def box17503_9_gram235_left : Option (Grid 11) := box17503_9_gram235_leftRows.map Grid.ofRows
private theorem box17503_9_gram235_left_eq : splitChild? row17503Orientation.signs box17503_9_gram234_left 0 0 1 10 (72774703502950) false = box17503_9_gram235_left := by decide +kernel

private def box17503_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram234_left 0 0 1 10 (72774703502950) true).map Grid.toRows)
private def box17503_9_gram235_right : Option (Grid 11) := box17503_9_gram235_rightRows.map Grid.ofRows
private theorem box17503_9_gram235_right_eq : splitChild? row17503Orientation.signs box17503_9_gram234_left 0 0 1 10 (72774703502950) true = box17503_9_gram235_right := by decide +kernel

private def box17503_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram235_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram236_run0 : Option (Grid 11) := box17503_9_gram236_run0Rows.map Grid.ofRows
private theorem box17503_9_gram236_run0_eq : (box17503_9_gram235_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram236_run0 := by decide +kernel

private theorem box17503_9_gram236_run : box17503_9_gram235_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram236_run0 :=
  box17503_9_gram236_run0_eq

private def box17503_9_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram236_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram236_left : Option (Grid 11) := box17503_9_gram236_leftRows.map Grid.ofRows
private theorem box17503_9_gram236_left_eq : splitChild? row17503Orientation.signs box17503_9_gram236_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram236_left := by decide +kernel

private def box17503_9_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram236_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram236_right : Option (Grid 11) := box17503_9_gram236_rightRows.map Grid.ofRows
private theorem box17503_9_gram236_right_eq : splitChild? row17503Orientation.signs box17503_9_gram236_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram236_right := by decide +kernel

private def box17503_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram236_left.bind (run row17503Orientation.signs 2 0x53a882a5))).map Grid.toRows)
private def box17503_9_gram237_run0 : Option (Grid 11) := box17503_9_gram237_run0Rows.map Grid.ofRows
private theorem box17503_9_gram237_run0_eq : (box17503_9_gram236_left.bind (run row17503Orientation.signs 2 0x53a882a5)) = box17503_9_gram237_run0 := by decide +kernel

private theorem box17503_9_gram237_run : box17503_9_gram236_left.bind (run row17503Orientation.signs 2 0x53a882a5) = box17503_9_gram237_run0 :=
  box17503_9_gram237_run0_eq

private def box17503_9_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram237_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram237_left : Option (Grid 11) := box17503_9_gram237_leftRows.map Grid.ofRows
private theorem box17503_9_gram237_left_eq : splitChild? row17503Orientation.signs box17503_9_gram237_run0 0 0 1 8 (125347651575098) false = box17503_9_gram237_left := by decide +kernel

private def box17503_9_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram237_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram237_right : Option (Grid 11) := box17503_9_gram237_rightRows.map Grid.ofRows
private theorem box17503_9_gram237_right_eq : splitChild? row17503Orientation.signs box17503_9_gram237_run0 0 0 1 8 (125347651575098) true = box17503_9_gram237_right := by decide +kernel

private def box17503_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram237_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a08771835183708350a287a1a08187318031))).map Grid.toRows)
private def box17503_9_gram238_run0 : Option (Grid 11) := box17503_9_gram238_run0Rows.map Grid.ofRows
private theorem box17503_9_gram238_run0_eq : (box17503_9_gram237_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a08771835183708350a287a1a08187318031)) = box17503_9_gram238_run0 := by decide +kernel

private def box17503_9_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram238_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a087))).map Grid.toRows)
private def box17503_9_gram238_run8 : Option (Grid 11) := box17503_9_gram238_run8Rows.map Grid.ofRows
private theorem box17503_9_gram238_run8_eq : (box17503_9_gram238_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a087)) = box17503_9_gram238_run8 := by decide +kernel

private def box17503_9_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram238_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a251))).map Grid.toRows)
private def box17503_9_gram238_run16 : Option (Grid 11) := box17503_9_gram238_run16Rows.map Grid.ofRows
private theorem box17503_9_gram238_run16_eq : (box17503_9_gram238_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728582a19781a251)) = box17503_9_gram238_run16 := by decide +kernel

private def box17503_9_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram238_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_9_gram238_run24 : Option (Grid 11) := box17503_9_gram238_run24Rows.map Grid.ofRows
private theorem box17503_9_gram238_run24_eq : (box17503_9_gram238_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_9_gram238_run24 := by decide +kernel

private theorem box17503_9_gram238_run : box17503_9_gram237_left.bind (run row17503Orientation.signs 25 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a08771835183708350a287a1a08187318031) = box17503_9_gram238_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a08771835183708350a287a1a08187318031 box17503_9_gram238_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a087 box17503_9_gram238_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a0879276a285728582a19781a251 box17503_9_gram238_run16_eq (box17503_9_gram238_run24_eq)))

def box17503_9_gram238 : Tree 11 := .close 25 0xa21021a9a0879276a285728582a19781a2518731a980215075a851a850a85187a08771835183708350a287a1a08187318031
private theorem box17503_9_gram238_checked : box17503_9_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram237_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram238_run (by decide +kernel)

private def box17503_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram237_right.bind (run row17503Orientation.signs 2 0x51838031))).map Grid.toRows)
private def box17503_9_gram239_run0 : Option (Grid 11) := box17503_9_gram239_run0Rows.map Grid.ofRows
private theorem box17503_9_gram239_run0_eq : (box17503_9_gram237_right.bind (run row17503Orientation.signs 2 0x51838031)) = box17503_9_gram239_run0 := by decide +kernel

private theorem box17503_9_gram239_run : box17503_9_gram237_right.bind (run row17503Orientation.signs 2 0x51838031) = box17503_9_gram239_run0 :=
  box17503_9_gram239_run0_eq

private def box17503_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram239_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram239_left : Option (Grid 11) := box17503_9_gram239_leftRows.map Grid.ofRows
private theorem box17503_9_gram239_left_eq : splitChild? row17503Orientation.signs box17503_9_gram239_run0 0 0 1 10 (60200535394214) false = box17503_9_gram239_left := by decide +kernel

private def box17503_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram239_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram239_right : Option (Grid 11) := box17503_9_gram239_rightRows.map Grid.ofRows
private theorem box17503_9_gram239_right_eq : splitChild? row17503Orientation.signs box17503_9_gram239_run0 0 0 1 10 (60200535394214) true = box17503_9_gram239_right := by decide +kernel

private def box17503_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram239_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a182a17481a25151a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram240_run0 : Option (Grid 11) := box17503_9_gram240_run0Rows.map Grid.ofRows
private theorem box17503_9_gram240_run0_eq : (box17503_9_gram239_left.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a182a17481a25151a887a384a1a381a081)) = box17503_9_gram240_run0 := by decide +kernel

private def box17503_9_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram240_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a1))).map Grid.toRows)
private def box17503_9_gram240_run8 : Option (Grid 11) := box17503_9_gram240_run8Rows.map Grid.ofRows
private theorem box17503_9_gram240_run8_eq : (box17503_9_gram240_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a1)) = box17503_9_gram240_run8 := by decide +kernel

private def box17503_9_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram240_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1))).map Grid.toRows)
private def box17503_9_gram240_run16 : Option (Grid 11) := box17503_9_gram240_run16Rows.map Grid.ofRows
private theorem box17503_9_gram240_run16_eq : (box17503_9_gram240_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a2857285a97475a1)) = box17503_9_gram240_run16 := by decide +kernel

private theorem box17503_9_gram240_run : box17503_9_gram239_left.bind (run row17503Orientation.signs 23 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a182a17481a25151a887a384a1a381a081) = box17503_9_gram240_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a182a17481a25151a887a384a1a381a081 box17503_9_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a1 box17503_9_gram240_run8_eq (box17503_9_gram240_run16_eq))

def box17503_9_gram240 : Tree 11 := .close 23 0xa21021a99276a2857285a97475a174a1978182a0a087a2857183708387a182a17481a25151a887a384a1a381a081
private theorem box17503_9_gram240_checked : box17503_9_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram239_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram240_run (by decide +kernel)

private def box17503_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram239_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a075a850a8918487a384a1a381a081a371))).map Grid.toRows)
private def box17503_9_gram241_run0 : Option (Grid 11) := box17503_9_gram241_run0Rows.map Grid.ofRows
private theorem box17503_9_gram241_run0_eq : (box17503_9_gram239_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a075a850a8918487a384a1a381a081a371)) = box17503_9_gram241_run0 := by decide +kernel

private def box17503_9_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram241_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a0))).map Grid.toRows)
private def box17503_9_gram241_run8 : Option (Grid 11) := box17503_9_gram241_run8Rows.map Grid.ofRows
private theorem box17503_9_gram241_run8_eq : (box17503_9_gram241_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a0)) = box17503_9_gram241_run8 := by decide +kernel

private def box17503_9_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram241_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1))).map Grid.toRows)
private def box17503_9_gram241_run16 : Option (Grid 11) := box17503_9_gram241_run16Rows.map Grid.ofRows
private theorem box17503_9_gram241_run16_eq : (box17503_9_gram241_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1)) = box17503_9_gram241_run16 := by decide +kernel

private def box17503_9_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram241_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187))).map Grid.toRows)
private def box17503_9_gram241_run24 : Option (Grid 11) := box17503_9_gram241_run24Rows.map Grid.ofRows
private theorem box17503_9_gram241_run24_eq : (box17503_9_gram241_run16.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187)) = box17503_9_gram241_run24 := by decide +kernel

private def box17503_9_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram241_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a980))).map Grid.toRows)
private def box17503_9_gram241_run32 : Option (Grid 11) := box17503_9_gram241_run32Rows.map Grid.ofRows
private theorem box17503_9_gram241_run32_eq : (box17503_9_gram241_run24.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a94242a182a042a021a0a980)) = box17503_9_gram241_run32 := by decide +kernel

private def box17503_9_gram241_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram241_run32.bind (run row17503Orientation.signs 3 0xa21021a99276))).map Grid.toRows)
private def box17503_9_gram241_run40 : Option (Grid 11) := box17503_9_gram241_run40Rows.map Grid.ofRows
private theorem box17503_9_gram241_run40_eq : (box17503_9_gram241_run32.bind (run row17503Orientation.signs 3 0xa21021a99276)) = box17503_9_gram241_run40 := by decide +kernel

private theorem box17503_9_gram241_run : box17503_9_gram239_right.bind (run row17503Orientation.signs 43 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a075a850a8918487a384a1a381a081a371) = box17503_9_gram241_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a075a850a8918487a384a1a381a081a371 box17503_9_gram241_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a0 box17503_9_gram241_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1 box17503_9_gram241_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187 box17503_9_gram241_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa21021a99276a2857285a94242a182a042a021a0a980 box17503_9_gram241_run32_eq (box17503_9_gram241_run40_eq)))))

def box17503_9_gram241 : Tree 11 := .close 43 0xa21021a99276a2857285a94242a182a042a021a0a98042989276a2857285905275a182a05187927650a275a182a1a2517251518775a1978151a8518787a175a14081904151a075a850a8918487a384a1a381a081a371
private theorem box17503_9_gram241_checked : box17503_9_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram239_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram241_run (by decide +kernel)

def box17503_9_gram239 : Tree 11 := .split 2 0x51838031 1 10 (60200535394214) box17503_9_gram240 box17503_9_gram241
private theorem box17503_9_gram239_checked : box17503_9_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram237_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram239_run box17503_9_gram239_left_eq box17503_9_gram239_right_eq box17503_9_gram240_checked box17503_9_gram241_checked

def box17503_9_gram237 : Tree 11 := .split 2 0x53a882a5 1 8 (125347651575098) box17503_9_gram238 box17503_9_gram239
private theorem box17503_9_gram237_checked : box17503_9_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram236_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram237_run box17503_9_gram237_left_eq box17503_9_gram237_right_eq box17503_9_gram238_checked box17503_9_gram239_checked

private def box17503_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram236_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_9_gram242_run0 : Option (Grid 11) := box17503_9_gram242_run0Rows.map Grid.ofRows
private theorem box17503_9_gram242_run0_eq : (box17503_9_gram236_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_9_gram242_run0 := by decide +kernel

private theorem box17503_9_gram242_run : box17503_9_gram236_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_9_gram242_run0 :=
  box17503_9_gram242_run0_eq

private def box17503_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram242_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram242_left : Option (Grid 11) := box17503_9_gram242_leftRows.map Grid.ofRows
private theorem box17503_9_gram242_left_eq : splitChild? row17503Orientation.signs box17503_9_gram242_run0 0 0 1 8 (125347651575098) false = box17503_9_gram242_left := by decide +kernel

private def box17503_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram242_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram242_right : Option (Grid 11) := box17503_9_gram242_rightRows.map Grid.ofRows
private theorem box17503_9_gram242_right_eq : splitChild? row17503Orientation.signs box17503_9_gram242_run0 0 0 1 8 (125347651575098) true = box17503_9_gram242_right := by decide +kernel

private def box17503_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram242_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731))).map Grid.toRows)
private def box17503_9_gram243_run0 : Option (Grid 11) := box17503_9_gram243_run0Rows.map Grid.ofRows
private theorem box17503_9_gram243_run0_eq : (box17503_9_gram242_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731)) = box17503_9_gram243_run0 := by decide +kernel

private theorem box17503_9_gram243_run : box17503_9_gram242_left.bind (run row17503Orientation.signs 6 0x87a1873171a887a3a3818731) = box17503_9_gram243_run0 :=
  box17503_9_gram243_run0_eq

def box17503_9_gram243 : Tree 11 := .close 6 0x87a1873171a887a3a3818731
private theorem box17503_9_gram243_checked : box17503_9_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram242_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram243_run (by decide +kernel)

private def box17503_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram242_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a25151a870a887a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram244_run0 : Option (Grid 11) := box17503_9_gram244_run0Rows.map Grid.ofRows
private theorem box17503_9_gram244_run0_eq : (box17503_9_gram242_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a25151a870a887a3518384a1a381a0818031)) = box17503_9_gram244_run0 := by decide +kernel

private def box17503_9_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram244_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a251))).map Grid.toRows)
private def box17503_9_gram244_run8 : Option (Grid 11) := box17503_9_gram244_run8Rows.map Grid.ofRows
private theorem box17503_9_gram244_run8_eq : (box17503_9_gram244_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a251)) = box17503_9_gram244_run8 := by decide +kernel

private def box17503_9_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram244_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1))).map Grid.toRows)
private def box17503_9_gram244_run16 : Option (Grid 11) := box17503_9_gram244_run16Rows.map Grid.ofRows
private theorem box17503_9_gram244_run16_eq : (box17503_9_gram244_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1)) = box17503_9_gram244_run16 := by decide +kernel

private def box17503_9_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram244_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_9_gram244_run24 : Option (Grid 11) := box17503_9_gram244_run24Rows.map Grid.ofRows
private theorem box17503_9_gram244_run24_eq : (box17503_9_gram244_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_9_gram244_run24 := by decide +kernel

private theorem box17503_9_gram244_run : box17503_9_gram242_right.bind (run row17503Orientation.signs 25 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a25151a870a887a3518384a1a381a0818031) = box17503_9_gram244_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a25151a870a887a3518384a1a381a0818031 box17503_9_gram244_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a251 box17503_9_gram244_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a99276a28572859184a97475a174a1 box17503_9_gram244_run16_eq (box17503_9_gram244_run24_eq)))

def box17503_9_gram244 : Tree 11 := .close 25 0xa21021a99276a28572859184a97475a174a19781748184a082a05187a08787a1a25151a870a887a3518384a1a381a0818031
private theorem box17503_9_gram244_checked : box17503_9_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram242_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram244_run (by decide +kernel)

def box17503_9_gram242 : Tree 11 := .split 2 0x53a8a381 1 8 (125347651575098) box17503_9_gram243 box17503_9_gram244
private theorem box17503_9_gram242_checked : box17503_9_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram236_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram242_run box17503_9_gram242_left_eq box17503_9_gram242_right_eq box17503_9_gram243_checked box17503_9_gram244_checked

def box17503_9_gram236 : Tree 11 := .split 3 0xa041408184a1 8 10 (-123071375937893) box17503_9_gram237 box17503_9_gram242
private theorem box17503_9_gram236_checked : box17503_9_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram235_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram236_run box17503_9_gram236_left_eq box17503_9_gram236_right_eq box17503_9_gram237_checked box17503_9_gram242_checked

private def box17503_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram235_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_9_gram245_run0 : Option (Grid 11) := box17503_9_gram245_run0Rows.map Grid.ofRows
private theorem box17503_9_gram245_run0_eq : (box17503_9_gram235_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_9_gram245_run0 := by decide +kernel

private theorem box17503_9_gram245_run : box17503_9_gram235_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_9_gram245_run0 :=
  box17503_9_gram245_run0_eq

private def box17503_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram245_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram245_left : Option (Grid 11) := box17503_9_gram245_leftRows.map Grid.ofRows
private theorem box17503_9_gram245_left_eq : splitChild? row17503Orientation.signs box17503_9_gram245_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram245_left := by decide +kernel

private def box17503_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram245_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram245_right : Option (Grid 11) := box17503_9_gram245_rightRows.map Grid.ofRows
private theorem box17503_9_gram245_right_eq : splitChild? row17503Orientation.signs box17503_9_gram245_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram245_right := by decide +kernel

private def box17503_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram245_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_9_gram246_run0 : Option (Grid 11) := box17503_9_gram246_run0Rows.map Grid.ofRows
private theorem box17503_9_gram246_run0_eq : (box17503_9_gram245_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_9_gram246_run0 := by decide +kernel

private theorem box17503_9_gram246_run : box17503_9_gram245_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_9_gram246_run0 :=
  box17503_9_gram246_run0_eq

private def box17503_9_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram246_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram246_left : Option (Grid 11) := box17503_9_gram246_leftRows.map Grid.ofRows
private theorem box17503_9_gram246_left_eq : splitChild? row17503Orientation.signs box17503_9_gram246_run0 0 0 1 8 (125347651575098) false = box17503_9_gram246_left := by decide +kernel

private def box17503_9_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram246_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram246_right : Option (Grid 11) := box17503_9_gram246_rightRows.map Grid.ofRows
private theorem box17503_9_gram246_right_eq : splitChild? row17503Orientation.signs box17503_9_gram246_run0 0 0 1 8 (125347651575098) true = box17503_9_gram246_right := by decide +kernel

private def box17503_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram246_left.bind (run row17503Orientation.signs 8 0x51a85183408175a853a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_9_gram247_run0 : Option (Grid 11) := box17503_9_gram247_run0Rows.map Grid.ofRows
private theorem box17503_9_gram247_run0_eq : (box17503_9_gram246_left.bind (run row17503Orientation.signs 8 0x51a85183408175a853a8a08384a1a38187318031)) = box17503_9_gram247_run0 := by decide +kernel

private def box17503_9_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram247_run0.bind (run row17503Orientation.signs 2 0x51a85183))).map Grid.toRows)
private def box17503_9_gram247_run8 : Option (Grid 11) := box17503_9_gram247_run8Rows.map Grid.ofRows
private theorem box17503_9_gram247_run8_eq : (box17503_9_gram247_run0.bind (run row17503Orientation.signs 2 0x51a85183)) = box17503_9_gram247_run8 := by decide +kernel

private theorem box17503_9_gram247_run : box17503_9_gram246_left.bind (run row17503Orientation.signs 10 0x51a85183408175a853a8a08384a1a38187318031) = box17503_9_gram247_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a85183408175a853a8a08384a1a38187318031 box17503_9_gram247_run0_eq (box17503_9_gram247_run8_eq)

private def box17503_9_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram247_run8 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram247_left : Option (Grid 11) := box17503_9_gram247_leftRows.map Grid.ofRows
private theorem box17503_9_gram247_left_eq : splitChild? row17503Orientation.signs box17503_9_gram247_run8 0 0 1 10 (85348871611685) false = box17503_9_gram247_left := by decide +kernel

private def box17503_9_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram247_run8 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram247_right : Option (Grid 11) := box17503_9_gram247_rightRows.map Grid.ofRows
private theorem box17503_9_gram247_right_eq : splitChild? row17503Orientation.signs box17503_9_gram247_run8 0 0 1 10 (85348871611685) true = box17503_9_gram247_right := by decide +kernel

private def box17503_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram247_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081))).map Grid.toRows)
private def box17503_9_gram248_run0 : Option (Grid 11) := box17503_9_gram248_run0Rows.map Grid.ofRows
private theorem box17503_9_gram248_run0_eq : (box17503_9_gram247_left.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081)) = box17503_9_gram248_run0 := by decide +kernel

private def box17503_9_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram248_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187))).map Grid.toRows)
private def box17503_9_gram248_run8 : Option (Grid 11) := box17503_9_gram248_run8Rows.map Grid.ofRows
private theorem box17503_9_gram248_run8_eq : (box17503_9_gram248_run0.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187)) = box17503_9_gram248_run8 := by decide +kernel

private def box17503_9_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram248_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_9_gram248_run16 : Option (Grid 11) := box17503_9_gram248_run16Rows.map Grid.ofRows
private theorem box17503_9_gram248_run16_eq : (box17503_9_gram248_run8.bind (run row17503Orientation.signs 8 0x8021218021308210321021a99276a28572859184a97475a1)) = box17503_9_gram248_run16 := by decide +kernel

private def box17503_9_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram248_run16.bind (run row17503Orientation.signs 4 0x8021218021308210))).map Grid.toRows)
private def box17503_9_gram248_run24 : Option (Grid 11) := box17503_9_gram248_run24Rows.map Grid.ofRows
private theorem box17503_9_gram248_run24_eq : (box17503_9_gram248_run16.bind (run row17503Orientation.signs 4 0x8021218021308210)) = box17503_9_gram248_run24 := by decide +kernel

private theorem box17503_9_gram248_run : box17503_9_gram247_left.bind (run row17503Orientation.signs 28 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081) = box17503_9_gram248_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081 box17503_9_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187 box17503_9_gram248_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8021218021308210321021a99276a28572859184a97475a1 box17503_9_gram248_run16_eq (box17503_9_gram248_run24_eq)))

def box17503_9_gram248 : Tree 11 := .close 28 0x8021218021308210321021a99276a28572859184a97475a174a182a197817481a251873184a05187a08791847183708387a175a184a1a081
private theorem box17503_9_gram248_checked : box17503_9_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram247_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram248_run (by decide +kernel)

private def box17503_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram247_right.bind (run row17503Orientation.signs 8 0xa251518787a175a175a887a384a1a081a371))).map Grid.toRows)
private def box17503_9_gram249_run0 : Option (Grid 11) := box17503_9_gram249_run0Rows.map Grid.ofRows
private theorem box17503_9_gram249_run0_eq : (box17503_9_gram247_right.bind (run row17503Orientation.signs 8 0xa251518787a175a175a887a384a1a081a371)) = box17503_9_gram249_run0 := by decide +kernel

private def box17503_9_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram249_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_9_gram249_run8 : Option (Grid 11) := box17503_9_gram249_run8Rows.map Grid.ofRows
private theorem box17503_9_gram249_run8_eq : (box17503_9_gram249_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_9_gram249_run8 := by decide +kernel

private theorem box17503_9_gram249_run : box17503_9_gram247_right.bind (run row17503Orientation.signs 9 0xa251518787a175a175a887a384a1a081a371) = box17503_9_gram249_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa251518787a175a175a887a384a1a081a371 box17503_9_gram249_run0_eq (box17503_9_gram249_run8_eq)

private def box17503_9_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram249_run8 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram249_left : Option (Grid 11) := box17503_9_gram249_leftRows.map Grid.ofRows
private theorem box17503_9_gram249_left_eq : splitChild? row17503Orientation.signs box17503_9_gram249_run8 0 0 8 10 (-135645544046629) false = box17503_9_gram249_left := by decide +kernel

private def box17503_9_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram249_run8 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram249_right : Option (Grid 11) := box17503_9_gram249_rightRows.map Grid.ofRows
private theorem box17503_9_gram249_right_eq : splitChild? row17503Orientation.signs box17503_9_gram249_run8 0 0 8 10 (-135645544046629) true = box17503_9_gram249_right := by decide +kernel

private def box17503_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram249_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a850a882a593849184a3814381a08184a0))).map Grid.toRows)
private def box17503_9_gram250_run0 : Option (Grid 11) := box17503_9_gram250_run0Rows.map Grid.ofRows
private theorem box17503_9_gram250_run0_eq : (box17503_9_gram249_left.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a850a882a593849184a3814381a08184a0)) = box17503_9_gram250_run0 := by decide +kernel

private def box17503_9_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram250_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a8))).map Grid.toRows)
private def box17503_9_gram250_run8 : Option (Grid 11) := box17503_9_gram250_run8Rows.map Grid.ofRows
private theorem box17503_9_gram250_run8_eq : (box17503_9_gram250_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a8)) = box17503_9_gram250_run8 := by decide +kernel

private def box17503_9_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram250_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a980))).map Grid.toRows)
private def box17503_9_gram250_run16 : Option (Grid 11) := box17503_9_gram250_run16Rows.map Grid.ofRows
private theorem box17503_9_gram250_run16_eq : (box17503_9_gram250_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a2857285978182a0a980)) = box17503_9_gram250_run16 := by decide +kernel

private def box17503_9_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram250_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_9_gram250_run24 : Option (Grid 11) := box17503_9_gram250_run24Rows.map Grid.ofRows
private theorem box17503_9_gram250_run24_eq : (box17503_9_gram250_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_9_gram250_run24 := by decide +kernel

private theorem box17503_9_gram250_run : box17503_9_gram249_left.bind (run row17503Orientation.signs 25 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a850a882a593849184a3814381a08184a0) = box17503_9_gram250_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a850a882a593849184a3814381a08184a0 box17503_9_gram250_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a8 box17503_9_gram250_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a89276a2857285978182a0a980 box17503_9_gram250_run16_eq (box17503_9_gram250_run24_eq)))

def box17503_9_gram250 : Tree 11 := .close 25 0x321021a932a89276a2857285978182a0a9802150a28550a275a182a1a251903151a850a882a593849184a3814381a08184a0
private theorem box17503_9_gram250_checked : box17503_9_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram250_run (by decide +kernel)

private def box17503_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram249_right.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a08791847183708350a287a184a1a08184a0))).map Grid.toRows)
private def box17503_9_gram251_run0 : Option (Grid 11) := box17503_9_gram251_run0Rows.map Grid.ofRows
private theorem box17503_9_gram251_run0_eq : (box17503_9_gram249_right.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a08791847183708350a287a184a1a08184a0)) = box17503_9_gram251_run0 := by decide +kernel

private def box17503_9_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram251_run0.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a087))).map Grid.toRows)
private def box17503_9_gram251_run8 : Option (Grid 11) := box17503_9_gram251_run8Rows.map Grid.ofRows
private theorem box17503_9_gram251_run8_eq : (box17503_9_gram251_run0.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a087)) = box17503_9_gram251_run8 := by decide +kernel

private def box17503_9_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram251_run8.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1))).map Grid.toRows)
private def box17503_9_gram251_run16 : Option (Grid 11) := box17503_9_gram251_run16Rows.map Grid.ofRows
private theorem box17503_9_gram251_run16_eq : (box17503_9_gram251_run8.bind (run row17503Orientation.signs 8 0x21a721877296a285728575a192a182a1)) = box17503_9_gram251_run16 := by decide +kernel

private theorem box17503_9_gram251_run : box17503_9_gram249_right.bind (run row17503Orientation.signs 24 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a08791847183708350a287a184a1a08184a0) = box17503_9_gram251_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a08791847183708350a287a184a1a08184a0 box17503_9_gram251_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a087 box17503_9_gram251_run8_eq (box17503_9_gram251_run16_eq))

def box17503_9_gram251 : Tree 11 := .close 24 0x21a721877296a285728575a192a182a1a9819781a251215051a850a85187a08791847183708350a287a184a1a08184a0
private theorem box17503_9_gram251_checked : box17503_9_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram249_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram251_run (by decide +kernel)

def box17503_9_gram249 : Tree 11 := .split 9 0xa251518787a175a175a887a384a1a081a371 8 10 (-135645544046629) box17503_9_gram250 box17503_9_gram251
private theorem box17503_9_gram249_checked : box17503_9_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram247_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram249_run box17503_9_gram249_left_eq box17503_9_gram249_right_eq box17503_9_gram250_checked box17503_9_gram251_checked

def box17503_9_gram247 : Tree 11 := .split 10 0x51a85183408175a853a8a08384a1a38187318031 1 10 (85348871611685) box17503_9_gram248 box17503_9_gram249
private theorem box17503_9_gram247_checked : box17503_9_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram246_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram247_run box17503_9_gram247_left_eq box17503_9_gram247_right_eq box17503_9_gram248_checked box17503_9_gram249_checked

private def box17503_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram246_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_9_gram252_run0 : Option (Grid 11) := box17503_9_gram252_run0Rows.map Grid.ofRows
private theorem box17503_9_gram252_run0_eq : (box17503_9_gram246_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_9_gram252_run0 := by decide +kernel

private theorem box17503_9_gram252_run : box17503_9_gram246_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_9_gram252_run0 :=
  box17503_9_gram252_run0_eq

private def box17503_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram252_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram252_left : Option (Grid 11) := box17503_9_gram252_leftRows.map Grid.ofRows
private theorem box17503_9_gram252_left_eq : splitChild? row17503Orientation.signs box17503_9_gram252_run0 0 0 1 10 (85348871611685) false = box17503_9_gram252_left := by decide +kernel

private def box17503_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram252_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram252_right : Option (Grid 11) := box17503_9_gram252_rightRows.map Grid.ofRows
private theorem box17503_9_gram252_right_eq : splitChild? row17503Orientation.signs box17503_9_gram252_run0 0 0 1 10 (85348871611685) true = box17503_9_gram252_right := by decide +kernel

private def box17503_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram252_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041))).map Grid.toRows)
private def box17503_9_gram253_run0 : Option (Grid 11) := box17503_9_gram253_run0Rows.map Grid.ofRows
private theorem box17503_9_gram253_run0_eq : (box17503_9_gram252_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041)) = box17503_9_gram253_run0 := by decide +kernel

private theorem box17503_9_gram253_run : box17503_9_gram252_left.bind (run row17503Orientation.signs 5 0x518353a8a381a371a041) = box17503_9_gram253_run0 :=
  box17503_9_gram253_run0_eq

private def box17503_9_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram253_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram253_left : Option (Grid 11) := box17503_9_gram253_leftRows.map Grid.ofRows
private theorem box17503_9_gram253_left_eq : splitChild? row17503Orientation.signs box17503_9_gram253_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram253_left := by decide +kernel

private def box17503_9_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram253_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram253_right : Option (Grid 11) := box17503_9_gram253_rightRows.map Grid.ofRows
private theorem box17503_9_gram253_right_eq : splitChild? row17503Orientation.signs box17503_9_gram253_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram253_right := by decide +kernel

private def box17503_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram253_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8518787a1904175a882a587a3a381a081))).map Grid.toRows)
private def box17503_9_gram254_run0 : Option (Grid 11) := box17503_9_gram254_run0Rows.map Grid.ofRows
private theorem box17503_9_gram254_run0_eq : (box17503_9_gram253_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8518787a1904175a882a587a3a381a081)) = box17503_9_gram254_run0 := by decide +kernel

private def box17503_9_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram254_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8))).map Grid.toRows)
private def box17503_9_gram254_run8 : Option (Grid 11) := box17503_9_gram254_run8Rows.map Grid.ofRows
private theorem box17503_9_gram254_run8_eq : (box17503_9_gram254_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8)) = box17503_9_gram254_run8 := by decide +kernel

private def box17503_9_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram254_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8))).map Grid.toRows)
private def box17503_9_gram254_run16 : Option (Grid 11) := box17503_9_gram254_run16Rows.map Grid.ofRows
private theorem box17503_9_gram254_run16_eq : (box17503_9_gram254_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285a082976292a172a182a02180213032a8)) = box17503_9_gram254_run16 := by decide +kernel

private def box17503_9_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram254_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_9_gram254_run24 : Option (Grid 11) := box17503_9_gram254_run24Rows.map Grid.ofRows
private theorem box17503_9_gram254_run24_eq : (box17503_9_gram254_run16.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_9_gram254_run24 := by decide +kernel

private theorem box17503_9_gram254_run : box17503_9_gram253_left.bind (run row17503Orientation.signs 28 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8518787a1904175a882a587a3a381a081) = box17503_9_gram254_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8518787a1904175a882a587a3a381a081 box17503_9_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8 box17503_9_gram254_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a285a082976292a172a182a02180213032a8 box17503_9_gram254_run16_eq (box17503_9_gram254_run24_eq)))

def box17503_9_gram254 : Tree 11 := .close 28 0xa21021a99276a285a082976292a172a182a02180213032a8a28582a0a98097a474a17481a25151a8518787a1904175a882a587a3a381a081
private theorem box17503_9_gram254_checked : box17503_9_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram254_run (by decide +kernel)

private def box17503_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram253_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081a251904184a051a887a384a140a1a081))).map Grid.toRows)
private def box17503_9_gram255_run0 : Option (Grid 11) := box17503_9_gram255_run0Rows.map Grid.ofRows
private theorem box17503_9_gram255_run0_eq : (box17503_9_gram253_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081a251904184a051a887a384a140a1a081)) = box17503_9_gram255_run0 := by decide +kernel

private def box17503_9_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram255_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081))).map Grid.toRows)
private def box17503_9_gram255_run8 : Option (Grid 11) := box17503_9_gram255_run8Rows.map Grid.ofRows
private theorem box17503_9_gram255_run8_eq : (box17503_9_gram255_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081)) = box17503_9_gram255_run8 := by decide +kernel

private def box17503_9_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram255_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a19781))).map Grid.toRows)
private def box17503_9_gram255_run16 : Option (Grid 11) := box17503_9_gram255_run16Rows.map Grid.ofRows
private theorem box17503_9_gram255_run16_eq : (box17503_9_gram255_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918475a19781)) = box17503_9_gram255_run16 := by decide +kernel

private theorem box17503_9_gram255_run : box17503_9_gram253_right.bind (run row17503Orientation.signs 24 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081a251904184a051a887a384a140a1a081) = box17503_9_gram255_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081a251904184a051a887a384a140a1a081 box17503_9_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081 box17503_9_gram255_run8_eq (box17503_9_gram255_run16_eq))

def box17503_9_gram255 : Tree 11 := .close 24 0xa21021a99276a2857285918475a1978184a082a0a9809184904387a143814081a251904184a051a887a384a140a1a081
private theorem box17503_9_gram255_checked : box17503_9_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram253_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram255_run (by decide +kernel)

def box17503_9_gram253 : Tree 11 := .split 5 0x518353a8a381a371a041 8 10 (-135645544046629) box17503_9_gram254 box17503_9_gram255
private theorem box17503_9_gram253_checked : box17503_9_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram252_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram253_run box17503_9_gram253_left_eq box17503_9_gram253_right_eq box17503_9_gram254_checked box17503_9_gram255_checked

private def box17503_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram252_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_9_gram256_run0 : Option (Grid 11) := box17503_9_gram256_run0Rows.map Grid.ofRows
private theorem box17503_9_gram256_run0_eq : (box17503_9_gram252_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_9_gram256_run0 := by decide +kernel

private theorem box17503_9_gram256_run : box17503_9_gram252_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_9_gram256_run0 :=
  box17503_9_gram256_run0_eq

private def box17503_9_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram256_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram256_left : Option (Grid 11) := box17503_9_gram256_leftRows.map Grid.ofRows
private theorem box17503_9_gram256_left_eq : splitChild? row17503Orientation.signs box17503_9_gram256_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram256_left := by decide +kernel

private def box17503_9_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram256_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram256_right : Option (Grid 11) := box17503_9_gram256_rightRows.map Grid.ofRows
private theorem box17503_9_gram256_right_eq : splitChild? row17503Orientation.signs box17503_9_gram256_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram256_right := by decide +kernel

private def box17503_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram256_left.bind (run row17503Orientation.signs 7 0x75a1a25151a8512050a882a5a081))).map Grid.toRows)
private def box17503_9_gram257_run0 : Option (Grid 11) := box17503_9_gram257_run0Rows.map Grid.ofRows
private theorem box17503_9_gram257_run0_eq : (box17503_9_gram256_left.bind (run row17503Orientation.signs 7 0x75a1a25151a8512050a882a5a081)) = box17503_9_gram257_run0 := by decide +kernel

private theorem box17503_9_gram257_run : box17503_9_gram256_left.bind (run row17503Orientation.signs 7 0x75a1a25151a8512050a882a5a081) = box17503_9_gram257_run0 :=
  box17503_9_gram257_run0_eq

private def box17503_9_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram257_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram257_left : Option (Grid 11) := box17503_9_gram257_leftRows.map Grid.ofRows
private theorem box17503_9_gram257_left_eq : splitChild? row17503Orientation.signs box17503_9_gram257_run0 0 0 1 8 (137542440410966) false = box17503_9_gram257_left := by decide +kernel

private def box17503_9_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram257_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram257_right : Option (Grid 11) := box17503_9_gram257_rightRows.map Grid.ofRows
private theorem box17503_9_gram257_right_eq : splitChild? row17503Orientation.signs box17503_9_gram257_run0 0 0 1 8 (137542440410966) true = box17503_9_gram257_right := by decide +kernel

private def box17503_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram257_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a192a1a981a25182a02180215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_9_gram258_run0 : Option (Grid 11) := box17503_9_gram258_run0Rows.map Grid.ofRows
private theorem box17503_9_gram258_run0_eq : (box17503_9_gram257_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a192a1a981a25182a02180215051a850a8918484a1a0818031)) = box17503_9_gram258_run0 := by decide +kernel

private def box17503_9_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram258_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a192a1a981a25182a0))).map Grid.toRows)
private def box17503_9_gram258_run8 : Option (Grid 11) := box17503_9_gram258_run8Rows.map Grid.ofRows
private theorem box17503_9_gram258_run8_eq : (box17503_9_gram258_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a192a1a981a25182a0)) = box17503_9_gram258_run8 := by decide +kernel

private theorem box17503_9_gram258_run : box17503_9_gram257_left.bind (run row17503Orientation.signs 16 0x927672a5a28597a192a1a981a25182a02180215051a850a8918484a1a0818031) = box17503_9_gram258_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x927672a5a28597a192a1a981a25182a02180215051a850a8918484a1a0818031 box17503_9_gram258_run0_eq (box17503_9_gram258_run8_eq)

def box17503_9_gram258 : Tree 11 := .close 16 0x927672a5a28597a192a1a981a25182a02180215051a850a8918484a1a0818031
private theorem box17503_9_gram258_checked : box17503_9_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram257_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram258_run (by decide +kernel)

private def box17503_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram257_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a285954397a154a1938143817251a94182a021a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram259_run0 : Option (Grid 11) := box17503_9_gram259_run0Rows.map Grid.ofRows
private theorem box17503_9_gram259_run0_eq : (box17503_9_gram257_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a285954397a154a1938143817251a94182a021a053a851a8918484a1a381a0818031)) = box17503_9_gram259_run0 := by decide +kernel

private def box17503_9_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram259_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a285954397a154a1938143817251a94182a0))).map Grid.toRows)
private def box17503_9_gram259_run8 : Option (Grid 11) := box17503_9_gram259_run8Rows.map Grid.ofRows
private theorem box17503_9_gram259_run8_eq : (box17503_9_gram259_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a985a285954397a154a1938143817251a94182a0)) = box17503_9_gram259_run8 := by decide +kernel

private def box17503_9_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram259_run8.bind (run row17503Orientation.signs 6 0x312021a932a89276a985a285))).map Grid.toRows)
private def box17503_9_gram259_run16 : Option (Grid 11) := box17503_9_gram259_run16Rows.map Grid.ofRows
private theorem box17503_9_gram259_run16_eq : (box17503_9_gram259_run8.bind (run row17503Orientation.signs 6 0x312021a932a89276a985a285)) = box17503_9_gram259_run16 := by decide +kernel

private theorem box17503_9_gram259_run : box17503_9_gram257_right.bind (run row17503Orientation.signs 22 0x312021a932a89276a985a285954397a154a1938143817251a94182a021a053a851a8918484a1a381a0818031) = box17503_9_gram259_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312021a932a89276a985a285954397a154a1938143817251a94182a021a053a851a8918484a1a381a0818031 box17503_9_gram259_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a89276a985a285954397a154a1938143817251a94182a0 box17503_9_gram259_run8_eq (box17503_9_gram259_run16_eq))

def box17503_9_gram259 : Tree 11 := .close 22 0x312021a932a89276a985a285954397a154a1938143817251a94182a021a053a851a8918484a1a381a0818031
private theorem box17503_9_gram259_checked : box17503_9_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram257_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram259_run (by decide +kernel)

def box17503_9_gram257 : Tree 11 := .split 7 0x75a1a25151a8512050a882a5a081 1 8 (137542440410966) box17503_9_gram258 box17503_9_gram259
private theorem box17503_9_gram257_checked : box17503_9_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram256_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram257_run box17503_9_gram257_left_eq box17503_9_gram257_right_eq box17503_9_gram258_checked box17503_9_gram259_checked

private def box17503_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram256_right.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980a25151a8518353a884a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram260_run0 : Option (Grid 11) := box17503_9_gram260_run0Rows.map Grid.ofRows
private theorem box17503_9_gram260_run0_eq : (box17503_9_gram256_right.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980a25151a8518353a884a140a1a381a081)) = box17503_9_gram260_run0 := by decide +kernel

private def box17503_9_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram260_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980))).map Grid.toRows)
private def box17503_9_gram260_run8 : Option (Grid 11) := box17503_9_gram260_run8Rows.map Grid.ofRows
private theorem box17503_9_gram260_run8_eq : (box17503_9_gram260_run0.bind (run row17503Orientation.signs 8 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980)) = box17503_9_gram260_run8 := by decide +kernel

private def box17503_9_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram260_run8.bind (run row17503Orientation.signs 7 0x42989276976292a172a142a182a0))).map Grid.toRows)
private def box17503_9_gram260_run16 : Option (Grid 11) := box17503_9_gram260_run16Rows.map Grid.ofRows
private theorem box17503_9_gram260_run16_eq : (box17503_9_gram260_run8.bind (run row17503Orientation.signs 7 0x42989276976292a172a142a182a0)) = box17503_9_gram260_run16 := by decide +kernel

private theorem box17503_9_gram260_run : box17503_9_gram256_right.bind (run row17503Orientation.signs 23 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980a25151a8518353a884a140a1a381a081) = box17503_9_gram260_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980a25151a8518353a884a140a1a381a081 box17503_9_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980 box17503_9_gram260_run8_eq (box17503_9_gram260_run16_eq))

def box17503_9_gram260 : Tree 11 := .close 23 0x42989276976292a172a142a182a021a0a285a08282a0a28582a042a0a980a25151a8518353a884a140a1a381a081
private theorem box17503_9_gram260_checked : box17503_9_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram256_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram260_run (by decide +kernel)

def box17503_9_gram256 : Tree 11 := .split 1 0xa041 8 10 (-135645544046629) box17503_9_gram257 box17503_9_gram260
private theorem box17503_9_gram256_checked : box17503_9_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram252_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram256_run box17503_9_gram256_left_eq box17503_9_gram256_right_eq box17503_9_gram257_checked box17503_9_gram260_checked

def box17503_9_gram252 : Tree 11 := .split 3 0x408184a18031 1 10 (85348871611685) box17503_9_gram253 box17503_9_gram256
private theorem box17503_9_gram252_checked : box17503_9_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram246_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram252_run box17503_9_gram252_left_eq box17503_9_gram252_right_eq box17503_9_gram253_checked box17503_9_gram256_checked

def box17503_9_gram246 : Tree 11 := .split 1 0x82a5 1 8 (125347651575098) box17503_9_gram247 box17503_9_gram252
private theorem box17503_9_gram246_checked : box17503_9_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram245_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram246_run box17503_9_gram246_left_eq box17503_9_gram246_right_eq box17503_9_gram247_checked box17503_9_gram252_checked

private def box17503_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram245_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_9_gram261_run0 : Option (Grid 11) := box17503_9_gram261_run0Rows.map Grid.ofRows
private theorem box17503_9_gram261_run0_eq : (box17503_9_gram245_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_9_gram261_run0 := by decide +kernel

private theorem box17503_9_gram261_run : box17503_9_gram245_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_9_gram261_run0 :=
  box17503_9_gram261_run0_eq

private def box17503_9_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram261_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram261_left : Option (Grid 11) := box17503_9_gram261_leftRows.map Grid.ofRows
private theorem box17503_9_gram261_left_eq : splitChild? row17503Orientation.signs box17503_9_gram261_run0 0 0 1 8 (125347651575098) false = box17503_9_gram261_left := by decide +kernel

private def box17503_9_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram261_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram261_right : Option (Grid 11) := box17503_9_gram261_rightRows.map Grid.ofRows
private theorem box17503_9_gram261_right_eq : splitChild? row17503Orientation.signs box17503_9_gram261_run0 0 0 1 8 (125347651575098) true = box17503_9_gram261_right := by decide +kernel

private def box17503_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram261_left.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a887a350a284a1a381a081408187318031))).map Grid.toRows)
private def box17503_9_gram262_run0 : Option (Grid 11) := box17503_9_gram262_run0Rows.map Grid.ofRows
private theorem box17503_9_gram262_run0_eq : (box17503_9_gram261_left.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a887a350a284a1a381a081408187318031)) = box17503_9_gram262_run0 := by decide +kernel

private def box17503_9_gram262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram262_run0.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a8))).map Grid.toRows)
private def box17503_9_gram262_run8 : Option (Grid 11) := box17503_9_gram262_run8Rows.map Grid.ofRows
private theorem box17503_9_gram262_run8_eq : (box17503_9_gram262_run0.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a8)) = box17503_9_gram262_run8 := by decide +kernel

private def box17503_9_gram262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram262_run8.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a0879184))).map Grid.toRows)
private def box17503_9_gram262_run16 : Option (Grid 11) := box17503_9_gram262_run16Rows.map Grid.ofRows
private theorem box17503_9_gram262_run16_eq : (box17503_9_gram262_run8.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a0879184)) = box17503_9_gram262_run16 := by decide +kernel

private def box17503_9_gram262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram262_run16.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a2518731))).map Grid.toRows)
private def box17503_9_gram262_run24 : Option (Grid 11) := box17503_9_gram262_run24Rows.map Grid.ofRows
private theorem box17503_9_gram262_run24_eq : (box17503_9_gram262_run16.bind (run row17503Orientation.signs 8 0x512021a950a85187a0879276a2857285918475a182a19781a2518731)) = box17503_9_gram262_run24 := by decide +kernel

private def box17503_9_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram262_run24.bind (run row17503Orientation.signs 6 0x512021a950a85187a0879276))).map Grid.toRows)
private def box17503_9_gram262_run32 : Option (Grid 11) := box17503_9_gram262_run32Rows.map Grid.ofRows
private theorem box17503_9_gram262_run32_eq : (box17503_9_gram262_run24.bind (run row17503Orientation.signs 6 0x512021a950a85187a0879276)) = box17503_9_gram262_run32 := by decide +kernel

private theorem box17503_9_gram262_run : box17503_9_gram261_left.bind (run row17503Orientation.signs 38 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a887a350a284a1a381a081408187318031) = box17503_9_gram262_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a887a350a284a1a381a081408187318031 box17503_9_gram262_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a8 box17503_9_gram262_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a0879184 box17503_9_gram262_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x512021a950a85187a0879276a2857285918475a182a19781a2518731 box17503_9_gram262_run24_eq (box17503_9_gram262_run32_eq))))

def box17503_9_gram262 : Tree 11 := .close 38 0x512021a950a85187a0879276a2857285918475a182a19781a251873184a0a980215051a850a85187a087918471835183708387a14081904184a075a887a350a284a1a381a081408187318031
private theorem box17503_9_gram262_checked : box17503_9_gram262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram261_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram262_run (by decide +kernel)

private def box17503_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram261_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031))).map Grid.toRows)
private def box17503_9_gram263_run0 : Option (Grid 11) := box17503_9_gram263_run0Rows.map Grid.ofRows
private theorem box17503_9_gram263_run0_eq : (box17503_9_gram261_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031)) = box17503_9_gram263_run0 := by decide +kernel

private theorem box17503_9_gram263_run : box17503_9_gram261_right.bind (run row17503Orientation.signs 4 0x518353a8a3818031) = box17503_9_gram263_run0 :=
  box17503_9_gram263_run0_eq

private def box17503_9_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram263_run0 0 0 1 10 (85348871611685) false).map Grid.toRows)
private def box17503_9_gram263_left : Option (Grid 11) := box17503_9_gram263_leftRows.map Grid.ofRows
private theorem box17503_9_gram263_left_eq : splitChild? row17503Orientation.signs box17503_9_gram263_run0 0 0 1 10 (85348871611685) false = box17503_9_gram263_left := by decide +kernel

private def box17503_9_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram263_run0 0 0 1 10 (85348871611685) true).map Grid.toRows)
private def box17503_9_gram263_right : Option (Grid 11) := box17503_9_gram263_rightRows.map Grid.ofRows
private theorem box17503_9_gram263_right_eq : splitChild? row17503Orientation.signs box17503_9_gram263_run0 0 0 1 10 (85348871611685) true = box17503_9_gram263_right := by decide +kernel

private def box17503_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram263_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a17481a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram264_run0 : Option (Grid 11) := box17503_9_gram264_run0Rows.map Grid.ofRows
private theorem box17503_9_gram264_run0_eq : (box17503_9_gram263_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a17481a25151a8918487a384a1a381a081)) = box17503_9_gram264_run0 := by decide +kernel

private def box17503_9_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram264_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a1))).map Grid.toRows)
private def box17503_9_gram264_run8 : Option (Grid 11) := box17503_9_gram264_run8Rows.map Grid.ofRows
private theorem box17503_9_gram264_run8_eq : (box17503_9_gram264_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a1)) = box17503_9_gram264_run8 := by decide +kernel

private def box17503_9_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram264_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1))).map Grid.toRows)
private def box17503_9_gram264_run16 : Option (Grid 11) := box17503_9_gram264_run16Rows.map Grid.ofRows
private theorem box17503_9_gram264_run16_eq : (box17503_9_gram264_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97475a1)) = box17503_9_gram264_run16 := by decide +kernel

private theorem box17503_9_gram264_run : box17503_9_gram263_left.bind (run row17503Orientation.signs 24 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a17481a25151a8918487a384a1a381a081) = box17503_9_gram264_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a17481a25151a8918487a384a1a381a081 box17503_9_gram264_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a1 box17503_9_gram264_run8_eq (box17503_9_gram264_run16_eq))

def box17503_9_gram264 : Tree 11 := .close 24 0xa21021a99276a28572859184a97475a174a1978184a082a05187a087718387a17481a25151a8918487a384a1a381a081
private theorem box17503_9_gram264_checked : box17503_9_gram264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram263_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram264_run (by decide +kernel)

private def box17503_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram263_right.bind (run row17503Orientation.signs 8 0xa251518782a575a14081a25151a85187a087708387a175a887a384a1a081a371))).map Grid.toRows)
private def box17503_9_gram265_run0 : Option (Grid 11) := box17503_9_gram265_run0Rows.map Grid.ofRows
private theorem box17503_9_gram265_run0_eq : (box17503_9_gram263_right.bind (run row17503Orientation.signs 8 0xa251518782a575a14081a25151a85187a087708387a175a887a384a1a081a371)) = box17503_9_gram265_run0 := by decide +kernel

private def box17503_9_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram265_run0.bind (run row17503Orientation.signs 8 0xa251518782a575a14081a25151a85187))).map Grid.toRows)
private def box17503_9_gram265_run8 : Option (Grid 11) := box17503_9_gram265_run8Rows.map Grid.ofRows
private theorem box17503_9_gram265_run8_eq : (box17503_9_gram265_run0.bind (run row17503Orientation.signs 8 0xa251518782a575a14081a25151a85187)) = box17503_9_gram265_run8 := by decide +kernel

private theorem box17503_9_gram265_run : box17503_9_gram263_right.bind (run row17503Orientation.signs 16 0xa251518782a575a14081a25151a85187a087708387a175a887a384a1a081a371) = box17503_9_gram265_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251518782a575a14081a25151a85187a087708387a175a887a384a1a081a371 box17503_9_gram265_run0_eq (box17503_9_gram265_run8_eq)

private def box17503_9_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram265_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram265_left : Option (Grid 11) := box17503_9_gram265_leftRows.map Grid.ofRows
private theorem box17503_9_gram265_left_eq : splitChild? row17503Orientation.signs box17503_9_gram265_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram265_left := by decide +kernel

private def box17503_9_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram265_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram265_right : Option (Grid 11) := box17503_9_gram265_rightRows.map Grid.ofRows
private theorem box17503_9_gram265_right_eq : splitChild? row17503Orientation.signs box17503_9_gram265_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram265_right := by decide +kernel

private def box17503_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram265_left.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781438184a082a051a882a59184a08184a0))).map Grid.toRows)
private def box17503_9_gram266_run0 : Option (Grid 11) := box17503_9_gram266_run0Rows.map Grid.ofRows
private theorem box17503_9_gram266_run0_eq : (box17503_9_gram265_left.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781438184a082a051a882a59184a08184a0)) = box17503_9_gram266_run0 := by decide +kernel

private def box17503_9_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram266_run0.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781))).map Grid.toRows)
private def box17503_9_gram266_run8 : Option (Grid 11) := box17503_9_gram266_run8Rows.map Grid.ofRows
private theorem box17503_9_gram266_run8_eq : (box17503_9_gram266_run0.bind (run row17503Orientation.signs 8 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781)) = box17503_9_gram266_run8 := by decide +kernel

private def box17503_9_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram266_run8.bind (run row17503Orientation.signs 7 0x9183934242a142a021a0321021a9))).map Grid.toRows)
private def box17503_9_gram266_run16 : Option (Grid 11) := box17503_9_gram266_run16Rows.map Grid.ofRows
private theorem box17503_9_gram266_run16_eq : (box17503_9_gram266_run8.bind (run row17503Orientation.signs 7 0x9183934242a142a021a0321021a9)) = box17503_9_gram266_run16 := by decide +kernel

private theorem box17503_9_gram266_run : box17503_9_gram265_left.bind (run row17503Orientation.signs 23 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781438184a082a051a882a59184a08184a0) = box17503_9_gram266_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781438184a082a051a882a59184a08184a0 box17503_9_gram266_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781 box17503_9_gram266_run8_eq (box17503_9_gram266_run16_eq))

def box17503_9_gram266 : Tree 11 := .close 23 0x9183934242a142a021a0321021a942989276a2857285918475a1a9819781438184a082a051a882a59184a08184a0
private theorem box17503_9_gram266_checked : box17503_9_gram266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram265_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram266_run (by decide +kernel)

private def box17503_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram265_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a087a285918487a184a1a08182a0))).map Grid.toRows)
private def box17503_9_gram267_run0 : Option (Grid 11) := box17503_9_gram267_run0Rows.map Grid.ofRows
private theorem box17503_9_gram267_run0_eq : (box17503_9_gram265_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a021a0a087a285918487a184a1a08182a0)) = box17503_9_gram267_run0 := by decide +kernel

private def box17503_9_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram267_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a981978182a0))).map Grid.toRows)
private def box17503_9_gram267_run8 : Option (Grid 11) := box17503_9_gram267_run8Rows.map Grid.ofRows
private theorem box17503_9_gram267_run8_eq : (box17503_9_gram267_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1a981978182a0)) = box17503_9_gram267_run8 := by decide +kernel

private theorem box17503_9_gram267_run : box17503_9_gram265_right.bind (run row17503Orientation.signs 15 0x21a77296a28592a1a981978182a021a0a087a285918487a184a1a08182a0) = box17503_9_gram267_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a1a981978182a021a0a087a285918487a184a1a08182a0 box17503_9_gram267_run0_eq (box17503_9_gram267_run8_eq)

def box17503_9_gram267 : Tree 11 := .close 15 0x21a77296a28592a1a981978182a021a0a087a285918487a184a1a08182a0
private theorem box17503_9_gram267_checked : box17503_9_gram267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram265_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram267_run (by decide +kernel)

def box17503_9_gram265 : Tree 11 := .split 16 0xa251518782a575a14081a25151a85187a087708387a175a887a384a1a081a371 8 10 (-110497207829158) box17503_9_gram266 box17503_9_gram267
private theorem box17503_9_gram265_checked : box17503_9_gram265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram263_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram265_run box17503_9_gram265_left_eq box17503_9_gram265_right_eq box17503_9_gram266_checked box17503_9_gram267_checked

def box17503_9_gram263 : Tree 11 := .split 4 0x518353a8a3818031 1 10 (85348871611685) box17503_9_gram264 box17503_9_gram265
private theorem box17503_9_gram263_checked : box17503_9_gram263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram261_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram263_run box17503_9_gram263_left_eq box17503_9_gram263_right_eq box17503_9_gram264_checked box17503_9_gram265_checked

def box17503_9_gram261 : Tree 11 := .split 3 0xa041408184a1 1 8 (125347651575098) box17503_9_gram262 box17503_9_gram263
private theorem box17503_9_gram261_checked : box17503_9_gram261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram245_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram261_run box17503_9_gram261_left_eq box17503_9_gram261_right_eq box17503_9_gram262_checked box17503_9_gram263_checked

def box17503_9_gram245 : Tree 11 := .split 1 0xa371 8 10 (-123071375937893) box17503_9_gram246 box17503_9_gram261
private theorem box17503_9_gram245_checked : box17503_9_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram235_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram245_run box17503_9_gram245_left_eq box17503_9_gram245_right_eq box17503_9_gram246_checked box17503_9_gram261_checked

def box17503_9_gram235 : Tree 11 := .split 0 0x0 1 10 (72774703502950) box17503_9_gram236 box17503_9_gram245
theorem box17503_9_gram235_checked : box17503_9_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram234_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram235_run box17503_9_gram235_left_eq box17503_9_gram235_right_eq box17503_9_gram236_checked box17503_9_gram245_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
