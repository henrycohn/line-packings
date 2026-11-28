module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram130_run : box17503_15_gram129_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram129_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram129_left

private def box17503_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_left 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram130_left : Option (Grid 11) := box17503_15_gram130_leftRows.map Grid.ofRows
private theorem box17503_15_gram130_left_eq : splitChild? row17503Orientation.signs box17503_15_gram129_left 0 0 8 10 (-127423732327198) false = box17503_15_gram130_left := by decide +kernel

private def box17503_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram129_left 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram130_right : Option (Grid 11) := box17503_15_gram130_rightRows.map Grid.ofRows
private theorem box17503_15_gram130_right_eq : splitChild? row17503Orientation.signs box17503_15_gram129_left 0 0 8 10 (-127423732327198) true = box17503_15_gram130_right := by decide +kernel

private def box17503_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram130_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_15_gram131_run0 : Option (Grid 11) := box17503_15_gram131_run0Rows.map Grid.ofRows
private theorem box17503_15_gram131_run0_eq : (box17503_15_gram130_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_15_gram131_run0 := by decide +kernel

private theorem box17503_15_gram131_run : box17503_15_gram130_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_15_gram131_run0 :=
  box17503_15_gram131_run0_eq

private def box17503_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram131_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram131_left : Option (Grid 11) := box17503_15_gram131_leftRows.map Grid.ofRows
private theorem box17503_15_gram131_left_eq : splitChild? row17503Orientation.signs box17503_15_gram131_run0 0 0 1 8 (177226635255925) false = box17503_15_gram131_left := by decide +kernel

private def box17503_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram131_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram131_right : Option (Grid 11) := box17503_15_gram131_rightRows.map Grid.ofRows
private theorem box17503_15_gram131_right_eq : splitChild? row17503Orientation.signs box17503_15_gram131_run0 0 0 1 8 (177226635255925) true = box17503_15_gram131_right := by decide +kernel

private def box17503_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram131_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a0875183708387a153a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram132_run0 : Option (Grid 11) := box17503_15_gram132_run0Rows.map Grid.ofRows
private theorem box17503_15_gram132_run0_eq : (box17503_15_gram131_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a0875183708387a153a8918487a384a1a381a0818031)) = box17503_15_gram132_run0 := by decide +kernel

private def box17503_15_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram132_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a08751837083))).map Grid.toRows)
private def box17503_15_gram132_run8 : Option (Grid 11) := box17503_15_gram132_run8Rows.map Grid.ofRows
private theorem box17503_15_gram132_run8_eq : (box17503_15_gram132_run0.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a08751837083)) = box17503_15_gram132_run8 := by decide +kernel

private def box17503_15_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram132_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1))).map Grid.toRows)
private def box17503_15_gram132_run16 : Option (Grid 11) := box17503_15_gram132_run16Rows.map Grid.ofRows
private theorem box17503_15_gram132_run16_eq : (box17503_15_gram132_run8.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1)) = box17503_15_gram132_run16 := by decide +kernel

private def box17503_15_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram132_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a0))).map Grid.toRows)
private def box17503_15_gram132_run24 : Option (Grid 11) := box17503_15_gram132_run24Rows.map Grid.ofRows
private theorem box17503_15_gram132_run24_eq : (box17503_15_gram132_run16.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a0)) = box17503_15_gram132_run24 := by decide +kernel

private def box17503_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram132_run24.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0))).map Grid.toRows)
private def box17503_15_gram132_run32 : Option (Grid 11) := box17503_15_gram132_run32Rows.map Grid.ofRows
private theorem box17503_15_gram132_run32_eq : (box17503_15_gram132_run24.bind (run row17503Orientation.signs 8 0x9276976297a192a1a2517251a92121a0)) = box17503_15_gram132_run32 := by decide +kernel

private theorem box17503_15_gram132_run : box17503_15_gram131_left.bind (run row17503Orientation.signs 40 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a0875183708387a153a8918487a384a1a381a0818031) = box17503_15_gram132_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a0875183708387a153a8918487a384a1a381a0818031 box17503_15_gram132_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a08751837083 box17503_15_gram132_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1 box17503_15_gram132_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a0 box17503_15_gram132_run24_eq (box17503_15_gram132_run32_eq))))

def box17503_15_gram132 : Tree 11 := .close 40 0x9276976297a192a1a2517251a92121a0a9809276905272a1a2519541904121a051875087927650a275a154a172a140a1a251518775a1978151a8a0875183708387a153a8918487a384a1a381a0818031
private theorem box17503_15_gram132_checked : box17503_15_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram132_run (by decide +kernel)

private def box17503_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram131_right.bind (run row17503Orientation.signs 8 0x403170a84381a041403184a14381a08184318031))).map Grid.toRows)
private def box17503_15_gram133_run0 : Option (Grid 11) := box17503_15_gram133_run0Rows.map Grid.ofRows
private theorem box17503_15_gram133_run0_eq : (box17503_15_gram131_right.bind (run row17503Orientation.signs 8 0x403170a84381a041403184a14381a08184318031)) = box17503_15_gram133_run0 := by decide +kernel

private def box17503_15_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram133_run0.bind (run row17503Orientation.signs 2 0x403170a8))).map Grid.toRows)
private def box17503_15_gram133_run8 : Option (Grid 11) := box17503_15_gram133_run8Rows.map Grid.ofRows
private theorem box17503_15_gram133_run8_eq : (box17503_15_gram133_run0.bind (run row17503Orientation.signs 2 0x403170a8)) = box17503_15_gram133_run8 := by decide +kernel

private theorem box17503_15_gram133_run : box17503_15_gram131_right.bind (run row17503Orientation.signs 10 0x403170a84381a041403184a14381a08184318031) = box17503_15_gram133_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x403170a84381a041403184a14381a08184318031 box17503_15_gram133_run0_eq (box17503_15_gram133_run8_eq)

private def box17503_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram133_run8 0 0 1 10 (16915968338578) false).map Grid.toRows)
private def box17503_15_gram133_left : Option (Grid 11) := box17503_15_gram133_leftRows.map Grid.ofRows
private theorem box17503_15_gram133_left_eq : splitChild? row17503Orientation.signs box17503_15_gram133_run8 0 0 1 10 (16915968338578) false = box17503_15_gram133_left := by decide +kernel

private def box17503_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram133_run8 0 0 1 10 (16915968338578) true).map Grid.toRows)
private def box17503_15_gram133_right : Option (Grid 11) := box17503_15_gram133_rightRows.map Grid.ofRows
private theorem box17503_15_gram133_right_eq : splitChild? row17503Orientation.signs box17503_15_gram133_run8 0 0 1 10 (16915968338578) true = box17503_15_gram133_right := by decide +kernel

private def box17503_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram133_left.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8a9849184a07384a170a140a1a381a041))).map Grid.toRows)
private def box17503_15_gram134_run0 : Option (Grid 11) := box17503_15_gram134_run0Rows.map Grid.ofRows
private theorem box17503_15_gram134_run0_eq : (box17503_15_gram133_left.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8a9849184a07384a170a140a1a381a041)) = box17503_15_gram134_run0 := by decide +kernel

private def box17503_15_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run0.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8))).map Grid.toRows)
private def box17503_15_gram134_run8 : Option (Grid 11) := box17503_15_gram134_run8Rows.map Grid.ofRows
private theorem box17503_15_gram134_run8_eq : (box17503_15_gram134_run0.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8)) = box17503_15_gram134_run8 := by decide +kernel

private def box17503_15_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run8.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a0414031))).map Grid.toRows)
private def box17503_15_gram134_run16 : Option (Grid 11) := box17503_15_gram134_run16Rows.map Grid.ofRows
private theorem box17503_15_gram134_run16_eq : (box17503_15_gram134_run8.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a0414031)) = box17503_15_gram134_run16 := by decide +kernel

private def box17503_15_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run16.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a2))).map Grid.toRows)
private def box17503_15_gram134_run24 : Option (Grid 11) := box17503_15_gram134_run24Rows.map Grid.ofRows
private theorem box17503_15_gram134_run24_eq : (box17503_15_gram134_run16.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a2)) = box17503_15_gram134_run24 := by decide +kernel

private def box17503_15_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run24.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a2515187))).map Grid.toRows)
private def box17503_15_gram134_run32 : Option (Grid 11) := box17503_15_gram134_run32Rows.map Grid.ofRows
private theorem box17503_15_gram134_run32_eq : (box17503_15_gram134_run24.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a2515187)) = box17503_15_gram134_run32 := by decide +kernel

private def box17503_15_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run32.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a290829050879276))).map Grid.toRows)
private def box17503_15_gram134_run40 : Option (Grid 11) := box17503_15_gram134_run40Rows.map Grid.ofRows
private theorem box17503_15_gram134_run40_eq : (box17503_15_gram134_run32.bind (run row17503Orientation.signs 8 0xa25121a0a28082a5a285a05282a0a290829050879276)) = box17503_15_gram134_run40 := by decide +kernel

private def box17503_15_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram134_run40.bind (run row17503Orientation.signs 3 0xa25121a0a280))).map Grid.toRows)
private def box17503_15_gram134_run48 : Option (Grid 11) := box17503_15_gram134_run48Rows.map Grid.ofRows
private theorem box17503_15_gram134_run48_eq : (box17503_15_gram134_run40.bind (run row17503Orientation.signs 3 0xa25121a0a280)) = box17503_15_gram134_run48 := by decide +kernel

private theorem box17503_15_gram134_run : box17503_15_gram133_left.bind (run row17503Orientation.signs 51 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8a9849184a07384a170a140a1a381a041) = box17503_15_gram134_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8a9849184a07384a170a140a1a381a041 box17503_15_gram134_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8 box17503_15_gram134_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a0414031 box17503_15_gram134_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a2 box17503_15_gram134_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a2515187 box17503_15_gram134_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a28082a5a285a05282a0a290829050879276 box17503_15_gram134_run40_eq (box17503_15_gram134_run48_eq))))))

def box17503_15_gram134 : Tree 11 := .close 51 0xa25121a0a28082a5a285a05282a0a2908290508792769084a073905275a172a140a1a25151875087927675a172a170a1a251518750a275a1518787a175a187a3a310a041403195a897a14381a941904151a051a850a8a9849184a07384a170a140a1a381a041
private theorem box17503_15_gram134_checked : box17503_15_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram133_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram134_run (by decide +kernel)

private def box17503_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram133_right.bind (run row17503Orientation.signs 4 0xa04197a19041a984))).map Grid.toRows)
private def box17503_15_gram135_run0 : Option (Grid 11) := box17503_15_gram135_run0Rows.map Grid.ofRows
private theorem box17503_15_gram135_run0_eq : (box17503_15_gram133_right.bind (run row17503Orientation.signs 4 0xa04197a19041a984)) = box17503_15_gram135_run0 := by decide +kernel

private theorem box17503_15_gram135_run : box17503_15_gram133_right.bind (run row17503Orientation.signs 4 0xa04197a19041a984) = box17503_15_gram135_run0 :=
  box17503_15_gram135_run0_eq

private def box17503_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram135_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram135_left : Option (Grid 11) := box17503_15_gram135_leftRows.map Grid.ofRows
private theorem box17503_15_gram135_left_eq : splitChild? row17503Orientation.signs box17503_15_gram135_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram135_left := by decide +kernel

private def box17503_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram135_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram135_right : Option (Grid 11) := box17503_15_gram135_rightRows.map Grid.ofRows
private theorem box17503_15_gram135_right_eq : splitChild? row17503Orientation.signs box17503_15_gram135_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram135_right := by decide +kernel

private def box17503_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram135_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a041403151a897a14381512050a8a98484a1a081))).map Grid.toRows)
private def box17503_15_gram136_run0 : Option (Grid 11) := box17503_15_gram136_run0Rows.map Grid.ofRows
private theorem box17503_15_gram136_run0_eq : (box17503_15_gram135_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a041403151a897a14381512050a8a98484a1a081)) = box17503_15_gram136_run0 := by decide +kernel

private def box17503_15_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram136_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a0414031))).map Grid.toRows)
private def box17503_15_gram136_run8 : Option (Grid 11) := box17503_15_gram136_run8Rows.map Grid.ofRows
private theorem box17503_15_gram136_run8_eq : (box17503_15_gram136_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a0414031)) = box17503_15_gram136_run8 := by decide +kernel

private def box17503_15_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram136_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a28572a1))).map Grid.toRows)
private def box17503_15_gram136_run16 : Option (Grid 11) := box17503_15_gram136_run16Rows.map Grid.ofRows
private theorem box17503_15_gram136_run16_eq : (box17503_15_gram136_run8.bind (run row17503Orientation.signs 6 0x8051512021a99276a28572a1)) = box17503_15_gram136_run16 := by decide +kernel

private theorem box17503_15_gram136_run : box17503_15_gram135_left.bind (run row17503Orientation.signs 22 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a041403151a897a14381512050a8a98484a1a081) = box17503_15_gram136_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a041403151a897a14381512050a8a98484a1a081 box17503_15_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a0414031 box17503_15_gram136_run8_eq (box17503_15_gram136_run16_eq))

def box17503_15_gram136 : Tree 11 := .close 22 0x8051512021a99276a28572a1a25182a021a0a25121a0a251a041403151a897a14381512050a8a98484a1a081
private theorem box17503_15_gram136_checked : box17503_15_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram135_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram136_run (by decide +kernel)

private def box17503_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram135_right.bind (run row17503Orientation.signs 8 0x9276a2517251518775a151a8518387a153a887a3a381))).map Grid.toRows)
private def box17503_15_gram137_run0 : Option (Grid 11) := box17503_15_gram137_run0Rows.map Grid.ofRows
private theorem box17503_15_gram137_run0_eq : (box17503_15_gram135_right.bind (run row17503Orientation.signs 8 0x9276a2517251518775a151a8518387a153a887a3a381)) = box17503_15_gram137_run0 := by decide +kernel

private def box17503_15_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram137_run0.bind (run row17503Orientation.signs 3 0x9276a2517251))).map Grid.toRows)
private def box17503_15_gram137_run8 : Option (Grid 11) := box17503_15_gram137_run8Rows.map Grid.ofRows
private theorem box17503_15_gram137_run8_eq : (box17503_15_gram137_run0.bind (run row17503Orientation.signs 3 0x9276a2517251)) = box17503_15_gram137_run8 := by decide +kernel

private theorem box17503_15_gram137_run : box17503_15_gram135_right.bind (run row17503Orientation.signs 11 0x9276a2517251518775a151a8518387a153a887a3a381) = box17503_15_gram137_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9276a2517251518775a151a8518387a153a887a3a381 box17503_15_gram137_run0_eq (box17503_15_gram137_run8_eq)

private def box17503_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram137_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram137_left : Option (Grid 11) := box17503_15_gram137_leftRows.map Grid.ofRows
private theorem box17503_15_gram137_left_eq : splitChild? row17503Orientation.signs box17503_15_gram137_run8 0 0 1 8 (189161105121101) false = box17503_15_gram137_left := by decide +kernel

private def box17503_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram137_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram137_right : Option (Grid 11) := box17503_15_gram137_rightRows.map Grid.ofRows
private theorem box17503_15_gram137_right_eq : splitChild? row17503Orientation.signs box17503_15_gram137_run8 0 0 1 8 (189161105121101) true = box17503_15_gram137_right := by decide +kernel

private def box17503_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram137_left.bind (run row17503Orientation.signs 8 0x512021a950a89276976292a172a1a25121a05187a98487a184a1a0818031))).map Grid.toRows)
private def box17503_15_gram138_run0 : Option (Grid 11) := box17503_15_gram138_run0Rows.map Grid.ofRows
private theorem box17503_15_gram138_run0_eq : (box17503_15_gram137_left.bind (run row17503Orientation.signs 8 0x512021a950a89276976292a172a1a25121a05187a98487a184a1a0818031)) = box17503_15_gram138_run0 := by decide +kernel

private def box17503_15_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram138_run0.bind (run row17503Orientation.signs 7 0x512021a950a89276976292a172a1))).map Grid.toRows)
private def box17503_15_gram138_run8 : Option (Grid 11) := box17503_15_gram138_run8Rows.map Grid.ofRows
private theorem box17503_15_gram138_run8_eq : (box17503_15_gram138_run0.bind (run row17503Orientation.signs 7 0x512021a950a89276976292a172a1)) = box17503_15_gram138_run8 := by decide +kernel

private theorem box17503_15_gram138_run : box17503_15_gram137_left.bind (run row17503Orientation.signs 15 0x512021a950a89276976292a172a1a25121a05187a98487a184a1a0818031) = box17503_15_gram138_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x512021a950a89276976292a172a1a25121a05187a98487a184a1a0818031 box17503_15_gram138_run0_eq (box17503_15_gram138_run8_eq)

def box17503_15_gram138 : Tree 11 := .close 15 0x512021a950a89276976292a172a1a25121a05187a98487a184a1a0818031
private theorem box17503_15_gram138_checked : box17503_15_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram138_run (by decide +kernel)

private def box17503_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram137_right.bind (run row17503Orientation.signs 8 0x907390a27092976292a172a190a170a1a251a041403121a051a8a9849384918484a14381a0818431))).map Grid.toRows)
private def box17503_15_gram139_run0 : Option (Grid 11) := box17503_15_gram139_run0Rows.map Grid.ofRows
private theorem box17503_15_gram139_run0_eq : (box17503_15_gram137_right.bind (run row17503Orientation.signs 8 0x907390a27092976292a172a190a170a1a251a041403121a051a8a9849384918484a14381a0818431)) = box17503_15_gram139_run0 := by decide +kernel

private def box17503_15_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram139_run0.bind (run row17503Orientation.signs 8 0x907390a27092976292a172a190a170a1a251a041403121a0))).map Grid.toRows)
private def box17503_15_gram139_run8 : Option (Grid 11) := box17503_15_gram139_run8Rows.map Grid.ofRows
private theorem box17503_15_gram139_run8_eq : (box17503_15_gram139_run0.bind (run row17503Orientation.signs 8 0x907390a27092976292a172a190a170a1a251a041403121a0)) = box17503_15_gram139_run8 := by decide +kernel

private def box17503_15_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram139_run8.bind (run row17503Orientation.signs 4 0x907390a270929762))).map Grid.toRows)
private def box17503_15_gram139_run16 : Option (Grid 11) := box17503_15_gram139_run16Rows.map Grid.ofRows
private theorem box17503_15_gram139_run16_eq : (box17503_15_gram139_run8.bind (run row17503Orientation.signs 4 0x907390a270929762)) = box17503_15_gram139_run16 := by decide +kernel

private theorem box17503_15_gram139_run : box17503_15_gram137_right.bind (run row17503Orientation.signs 20 0x907390a27092976292a172a190a170a1a251a041403121a051a8a9849384918484a14381a0818431) = box17503_15_gram139_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x907390a27092976292a172a190a170a1a251a041403121a051a8a9849384918484a14381a0818431 box17503_15_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x907390a27092976292a172a190a170a1a251a041403121a0 box17503_15_gram139_run8_eq (box17503_15_gram139_run16_eq))

def box17503_15_gram139 : Tree 11 := .close 20 0x907390a27092976292a172a190a170a1a251a041403121a051a8a9849384918484a14381a0818431
private theorem box17503_15_gram139_checked : box17503_15_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram139_run (by decide +kernel)

def box17503_15_gram137 : Tree 11 := .split 11 0x9276a2517251518775a151a8518387a153a887a3a381 1 8 (189161105121101) box17503_15_gram138 box17503_15_gram139
private theorem box17503_15_gram137_checked : box17503_15_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram137_run box17503_15_gram137_left_eq box17503_15_gram137_right_eq box17503_15_gram138_checked box17503_15_gram139_checked

def box17503_15_gram135 : Tree 11 := .split 4 0xa04197a19041a984 8 10 (-139702372770378) box17503_15_gram136 box17503_15_gram137
private theorem box17503_15_gram135_checked : box17503_15_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram135_run box17503_15_gram135_left_eq box17503_15_gram135_right_eq box17503_15_gram136_checked box17503_15_gram137_checked

def box17503_15_gram133 : Tree 11 := .split 10 0x403170a84381a041403184a14381a08184318031 1 10 (16915968338578) box17503_15_gram134 box17503_15_gram135
private theorem box17503_15_gram133_checked : box17503_15_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram131_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram133_run box17503_15_gram133_left_eq box17503_15_gram133_right_eq box17503_15_gram134_checked box17503_15_gram135_checked

def box17503_15_gram131 : Tree 11 := .split 3 0xa04140314381 1 8 (177226635255925) box17503_15_gram132 box17503_15_gram133
private theorem box17503_15_gram131_checked : box17503_15_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram131_run box17503_15_gram131_left_eq box17503_15_gram131_right_eq box17503_15_gram132_checked box17503_15_gram133_checked

private def box17503_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram130_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_15_gram140_run0 : Option (Grid 11) := box17503_15_gram140_run0Rows.map Grid.ofRows
private theorem box17503_15_gram140_run0_eq : (box17503_15_gram130_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_15_gram140_run0 := by decide +kernel

private theorem box17503_15_gram140_run : box17503_15_gram130_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_15_gram140_run0 :=
  box17503_15_gram140_run0_eq

private def box17503_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram140_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram140_left : Option (Grid 11) := box17503_15_gram140_leftRows.map Grid.ofRows
private theorem box17503_15_gram140_left_eq : splitChild? row17503Orientation.signs box17503_15_gram140_run0 0 0 1 8 (177226635255925) false = box17503_15_gram140_left := by decide +kernel

private def box17503_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram140_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram140_right : Option (Grid 11) := box17503_15_gram140_rightRows.map Grid.ofRows
private theorem box17503_15_gram140_right_eq : splitChild? row17503Orientation.signs box17503_15_gram140_run0 0 0 1 8 (177226635255925) true = box17503_15_gram140_right := by decide +kernel

private def box17503_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram140_left.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a14381a25151a8918487a3518384a1a381))).map Grid.toRows)
private def box17503_15_gram141_run0 : Option (Grid 11) := box17503_15_gram141_run0Rows.map Grid.ofRows
private theorem box17503_15_gram141_run0_eq : (box17503_15_gram140_left.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a14381a25151a8918487a3518384a1a381)) = box17503_15_gram141_run0 := by decide +kernel

private def box17503_15_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram141_run0.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a1))).map Grid.toRows)
private def box17503_15_gram141_run8 : Option (Grid 11) := box17503_15_gram141_run8Rows.map Grid.ofRows
private theorem box17503_15_gram141_run8_eq : (box17503_15_gram141_run0.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a1)) = box17503_15_gram141_run8 := by decide +kernel

private def box17503_15_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram141_run8.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041))).map Grid.toRows)
private def box17503_15_gram141_run16 : Option (Grid 11) := box17503_15_gram141_run16Rows.map Grid.ofRows
private theorem box17503_15_gram141_run16_eq : (box17503_15_gram141_run8.bind (run row17503Orientation.signs 8 0xa94292a1a251a92142a021a0a980927642a19781a25172519041)) = box17503_15_gram141_run16 := by decide +kernel

private def box17503_15_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram141_run16.bind (run row17503Orientation.signs 5 0xa94292a1a251a92142a0))).map Grid.toRows)
private def box17503_15_gram141_run24 : Option (Grid 11) := box17503_15_gram141_run24Rows.map Grid.ofRows
private theorem box17503_15_gram141_run24_eq : (box17503_15_gram141_run16.bind (run row17503Orientation.signs 5 0xa94292a1a251a92142a0)) = box17503_15_gram141_run24 := by decide +kernel

private theorem box17503_15_gram141_run : box17503_15_gram140_left.bind (run row17503Orientation.signs 29 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a14381a25151a8918487a3518384a1a381) = box17503_15_gram141_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a14381a25151a8918487a3518384a1a381 box17503_15_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a1 box17503_15_gram141_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa94292a1a251a92142a021a0a980927642a19781a25172519041 box17503_15_gram141_run16_eq (box17503_15_gram141_run24_eq)))

def box17503_15_gram141 : Tree 11 := .close 29 0xa94292a1a251a92142a021a0a980927642a19781a25172519041403121a05187a0877083a07387a175a14381a25151a8918487a3518384a1a381
private theorem box17503_15_gram141_checked : box17503_15_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram140_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram141_run (by decide +kernel)

private def box17503_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram140_right.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a1438175a8918487a384a1a381a08184318031))).map Grid.toRows)
private def box17503_15_gram142_run0 : Option (Grid 11) := box17503_15_gram142_run0Rows.map Grid.ofRows
private theorem box17503_15_gram142_run0_eq : (box17503_15_gram140_right.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a1438175a8918487a384a1a381a08184318031)) = box17503_15_gram142_run0 := by decide +kernel

private def box17503_15_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run0.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a14381))).map Grid.toRows)
private def box17503_15_gram142_run8 : Option (Grid 11) := box17503_15_gram142_run8Rows.map Grid.ofRows
private theorem box17503_15_gram142_run8_eq : (box17503_15_gram142_run0.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a14381)) = box17503_15_gram142_run8 := by decide +kernel

private def box17503_15_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run8.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041))).map Grid.toRows)
private def box17503_15_gram142_run16 : Option (Grid 11) := box17503_15_gram142_run16Rows.map Grid.ofRows
private theorem box17503_15_gram142_run16_eq : (box17503_15_gram142_run8.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041)) = box17503_15_gram142_run16 := by decide +kernel

private def box17503_15_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run16.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1))).map Grid.toRows)
private def box17503_15_gram142_run24 : Option (Grid 11) := box17503_15_gram142_run24Rows.map Grid.ofRows
private theorem box17503_15_gram142_run24_eq : (box17503_15_gram142_run16.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1)) = box17503_15_gram142_run24 := by decide +kernel

private def box17503_15_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run24.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a05187))).map Grid.toRows)
private def box17503_15_gram142_run32 : Option (Grid 11) := box17503_15_gram142_run32Rows.map Grid.ofRows
private theorem box17503_15_gram142_run32_eq : (box17503_15_gram142_run24.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a05187)) = box17503_15_gram142_run32 := by decide +kernel

private def box17503_15_gram142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run32.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a98051879276))).map Grid.toRows)
private def box17503_15_gram142_run40 : Option (Grid 11) := box17503_15_gram142_run40Rows.map Grid.ofRows
private theorem box17503_15_gram142_run40_eq : (box17503_15_gram142_run32.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a98051879276)) = box17503_15_gram142_run40 := by decide +kernel

private def box17503_15_gram142_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run40.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a29762))).map Grid.toRows)
private def box17503_15_gram142_run48 : Option (Grid 11) := box17503_15_gram142_run48Rows.map Grid.ofRows
private theorem box17503_15_gram142_run48_eq : (box17503_15_gram142_run40.bind (run row17503Orientation.signs 8 0xa942a251a92142a021a04298927691a29762)) = box17503_15_gram142_run48 := by decide +kernel

private def box17503_15_gram142_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram142_run48.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_15_gram142_run56 : Option (Grid 11) := box17503_15_gram142_run56Rows.map Grid.ofRows
private theorem box17503_15_gram142_run56_eq : (box17503_15_gram142_run48.bind (run row17503Orientation.signs 1 0xa942)) = box17503_15_gram142_run56 := by decide +kernel

private theorem box17503_15_gram142_run : box17503_15_gram140_right.bind (run row17503Orientation.signs 57 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a1438175a8918487a384a1a381a08184318031) = box17503_15_gram142_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a1438175a8918487a384a1a381a08184318031 box17503_15_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 41 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a14381 box17503_15_gram142_run8_eq (run_from_eq row17503Orientation.signs 8 33 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041 box17503_15_gram142_run16_eq (run_from_eq row17503Orientation.signs 8 25 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1 box17503_15_gram142_run24_eq (run_from_eq row17503Orientation.signs 8 17 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a05187 box17503_15_gram142_run32_eq (run_from_eq row17503Orientation.signs 8 9 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a98051879276 box17503_15_gram142_run40_eq (run_from_eq row17503Orientation.signs 8 1 0xa942a251a92142a021a04298927691a29762 box17503_15_gram142_run48_eq (box17503_15_gram142_run56_eq)))))))

def box17503_15_gram142 : Tree 11 := .close 57 0xa942a251a92142a021a04298927691a2976292a172a19781a25121a0a9805187927691a2905275a1a251725182a021a051875087927650a2a251725121a0a98075a1a2515187904375a140a19781a0419041403151a85187a0875183708387a1438175a8918487a384a1a381a08184318031
private theorem box17503_15_gram142_checked : box17503_15_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram140_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram142_run (by decide +kernel)

def box17503_15_gram140 : Tree 11 := .split 2 0x53a8a381 1 8 (177226635255925) box17503_15_gram141 box17503_15_gram142
private theorem box17503_15_gram140_checked : box17503_15_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram130_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram140_run box17503_15_gram140_left_eq box17503_15_gram140_right_eq box17503_15_gram141_checked box17503_15_gram142_checked

def box17503_15_gram130 : Tree 11 := .split 0 0x0 8 10 (-127423732327198) box17503_15_gram131 box17503_15_gram140
theorem box17503_15_gram130_checked : box17503_15_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram130_run box17503_15_gram130_left_eq box17503_15_gram130_right_eq box17503_15_gram131_checked box17503_15_gram140_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
