module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram119_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_13_gram120_run0 : Option (Grid 11) := box17503_13_gram120_run0Rows.map Grid.ofRows
private theorem box17503_13_gram120_run0_eq : (box17503_13_gram119_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_13_gram120_run0 := by decide +kernel

private theorem box17503_13_gram120_run : box17503_13_gram119_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_13_gram120_run0 :=
  box17503_13_gram120_run0_eq

private def box17503_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram120_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram120_left : Option (Grid 11) := box17503_13_gram120_leftRows.map Grid.ofRows
private theorem box17503_13_gram120_left_eq : splitChild? row17503Orientation.signs box17503_13_gram120_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram120_left := by decide +kernel

private def box17503_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram120_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram120_right : Option (Grid 11) := box17503_13_gram120_rightRows.map Grid.ofRows
private theorem box17503_13_gram120_right_eq : splitChild? row17503Orientation.signs box17503_13_gram120_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram120_right := by decide +kernel

private def box17503_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram120_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_13_gram121_run0 : Option (Grid 11) := box17503_13_gram121_run0Rows.map Grid.ofRows
private theorem box17503_13_gram121_run0_eq : (box17503_13_gram120_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_13_gram121_run0 := by decide +kernel

private theorem box17503_13_gram121_run : box17503_13_gram120_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_13_gram121_run0 :=
  box17503_13_gram121_run0_eq

private def box17503_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram121_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram121_left : Option (Grid 11) := box17503_13_gram121_leftRows.map Grid.ofRows
private theorem box17503_13_gram121_left_eq : splitChild? row17503Orientation.signs box17503_13_gram121_run0 0 0 1 8 (176191523173517) false = box17503_13_gram121_left := by decide +kernel

private def box17503_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram121_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram121_right : Option (Grid 11) := box17503_13_gram121_rightRows.map Grid.ofRows
private theorem box17503_13_gram121_right_eq : splitChild? row17503Orientation.signs box17503_13_gram121_run0 0 0 1 8 (176191523173517) true = box17503_13_gram121_right := by decide +kernel

private def box17503_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram121_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183708387a153a8918487a3a381a0818031))).map Grid.toRows)
private def box17503_13_gram122_run0 : Option (Grid 11) := box17503_13_gram122_run0Rows.map Grid.ofRows
private theorem box17503_13_gram122_run0_eq : (box17503_13_gram121_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183708387a153a8918487a3a381a0818031)) = box17503_13_gram122_run0 := by decide +kernel

private def box17503_13_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram122_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183))).map Grid.toRows)
private def box17503_13_gram122_run8 : Option (Grid 11) := box17503_13_gram122_run8Rows.map Grid.ofRows
private theorem box17503_13_gram122_run8_eq : (box17503_13_gram122_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183)) = box17503_13_gram122_run8 := by decide +kernel

private def box17503_13_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram122_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a1))).map Grid.toRows)
private def box17503_13_gram122_run16 : Option (Grid 11) := box17503_13_gram122_run16Rows.map Grid.ofRows
private theorem box17503_13_gram122_run16_eq : (box17503_13_gram122_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a1)) = box17503_13_gram122_run16 := by decide +kernel

private def box17503_13_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram122_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541))).map Grid.toRows)
private def box17503_13_gram122_run24 : Option (Grid 11) := box17503_13_gram122_run24Rows.map Grid.ofRows
private theorem box17503_13_gram122_run24_eq : (box17503_13_gram122_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541)) = box17503_13_gram122_run24 := by decide +kernel

private def box17503_13_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram122_run24.bind (run row17503Orientation.signs 7 0x976297a192a172a1a251a92121a0))).map Grid.toRows)
private def box17503_13_gram122_run32 : Option (Grid 11) := box17503_13_gram122_run32Rows.map Grid.ofRows
private theorem box17503_13_gram122_run32_eq : (box17503_13_gram122_run24.bind (run row17503Orientation.signs 7 0x976297a192a172a1a251a92121a0)) = box17503_13_gram122_run32 := by decide +kernel

private theorem box17503_13_gram122_run : box17503_13_gram121_left.bind (run row17503Orientation.signs 39 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183708387a153a8918487a3a381a0818031) = box17503_13_gram122_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183708387a153a8918487a3a381a0818031 box17503_13_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183 box17503_13_gram122_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a1 box17503_13_gram122_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541 box17503_13_gram122_run24_eq (box17503_13_gram122_run32_eq))))

def box17503_13_gram122 : Tree 11 := .close 39 0x976297a192a172a1a251a92121a0a98051879276905275a172a1a2519541904121a051875087927650a275a154a172a140a19781a25151a85187a0875183708387a153a8918487a3a381a0818031
private theorem box17503_13_gram122_checked : box17503_13_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram121_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram122_run (by decide +kernel)

private def box17503_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram121_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a041403170a84381a041403151a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram123_run0 : Option (Grid 11) := box17503_13_gram123_run0Rows.map Grid.ofRows
private theorem box17503_13_gram123_run0_eq : (box17503_13_gram121_right.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a041403170a84381a041403151a884a1a3814381a08184318031)) = box17503_13_gram123_run0 := by decide +kernel

private def box17503_13_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram123_run0.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a041403170a84381a041))).map Grid.toRows)
private def box17503_13_gram123_run8 : Option (Grid 11) := box17503_13_gram123_run8Rows.map Grid.ofRows
private theorem box17503_13_gram123_run8_eq : (box17503_13_gram123_run0.bind (run row17503Orientation.signs 8 0x50a8a07370a1a07370a1a041403170a84381a041)) = box17503_13_gram123_run8 := by decide +kernel

private def box17503_13_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram123_run8.bind (run row17503Orientation.signs 2 0x50a8a073))).map Grid.toRows)
private def box17503_13_gram123_run16 : Option (Grid 11) := box17503_13_gram123_run16Rows.map Grid.ofRows
private theorem box17503_13_gram123_run16_eq : (box17503_13_gram123_run8.bind (run row17503Orientation.signs 2 0x50a8a073)) = box17503_13_gram123_run16 := by decide +kernel

private theorem box17503_13_gram123_run : box17503_13_gram121_right.bind (run row17503Orientation.signs 18 0x50a8a07370a1a07370a1a041403170a84381a041403151a884a1a3814381a08184318031) = box17503_13_gram123_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x50a8a07370a1a07370a1a041403170a84381a041403151a884a1a3814381a08184318031 box17503_13_gram123_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x50a8a07370a1a07370a1a041403170a84381a041 box17503_13_gram123_run8_eq (box17503_13_gram123_run16_eq))

private def box17503_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram123_run16 0 0 1 10 (14568752610477) false).map Grid.toRows)
private def box17503_13_gram123_left : Option (Grid 11) := box17503_13_gram123_leftRows.map Grid.ofRows
private theorem box17503_13_gram123_left_eq : splitChild? row17503Orientation.signs box17503_13_gram123_run16 0 0 1 10 (14568752610477) false = box17503_13_gram123_left := by decide +kernel

private def box17503_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram123_run16 0 0 1 10 (14568752610477) true).map Grid.toRows)
private def box17503_13_gram123_right : Option (Grid 11) := box17503_13_gram123_rightRows.map Grid.ofRows
private theorem box17503_13_gram123_right_eq : splitChild? row17503Orientation.signs box17503_13_gram123_run16 0 0 1 10 (14568752610477) true = box17503_13_gram123_right := by decide +kernel

private def box17503_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram123_left.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120))).map Grid.toRows)
private def box17503_13_gram124_run0 : Option (Grid 11) := box17503_13_gram124_run0Rows.map Grid.ofRows
private theorem box17503_13_gram124_run0_eq : (box17503_13_gram123_left.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120)) = box17503_13_gram124_run0 := by decide +kernel

private def box17503_13_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram124_run0.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8))).map Grid.toRows)
private def box17503_13_gram124_run8 : Option (Grid 11) := box17503_13_gram124_run8Rows.map Grid.ofRows
private theorem box17503_13_gram124_run8_eq : (box17503_13_gram124_run0.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8)) = box17503_13_gram124_run8 := by decide +kernel

private def box17503_13_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram124_run8.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187))).map Grid.toRows)
private def box17503_13_gram124_run16 : Option (Grid 11) := box17503_13_gram124_run16Rows.map Grid.ofRows
private theorem box17503_13_gram124_run16_eq : (box17503_13_gram124_run8.bind (run row17503Orientation.signs 8 0x8051512021a95087927675a172a1a25121505187)) = box17503_13_gram124_run16 := by decide +kernel

private def box17503_13_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram124_run16.bind (run row17503Orientation.signs 2 0x80515120))).map Grid.toRows)
private def box17503_13_gram124_run24 : Option (Grid 11) := box17503_13_gram124_run24Rows.map Grid.ofRows
private theorem box17503_13_gram124_run24_eq : (box17503_13_gram124_run16.bind (run row17503Orientation.signs 2 0x80515120)) = box17503_13_gram124_run24 := by decide +kernel

private theorem box17503_13_gram124_run : box17503_13_gram123_left.bind (run row17503Orientation.signs 26 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120) = box17503_13_gram124_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120 box17503_13_gram124_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a8 box17503_13_gram124_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8051512021a95087927675a172a1a25121505187 box17503_13_gram124_run16_eq (box17503_13_gram124_run24_eq)))

def box17503_13_gram124 : Tree 11 := .close 26 0x8051512021a95087927675a172a1a25121505187508750a297a187a175a1a251a94151a85187a98487a375a184a1a381a0415120
private theorem box17503_13_gram124_checked : box17503_13_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram123_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram124_run (by decide +kernel)

private def box17503_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram123_right.bind (run row17503Orientation.signs 8 0x75a197a19041512050a8a98484a1a081))).map Grid.toRows)
private def box17503_13_gram125_run0 : Option (Grid 11) := box17503_13_gram125_run0Rows.map Grid.ofRows
private theorem box17503_13_gram125_run0_eq : (box17503_13_gram123_right.bind (run row17503Orientation.signs 8 0x75a197a19041512050a8a98484a1a081)) = box17503_13_gram125_run0 := by decide +kernel

private theorem box17503_13_gram125_run : box17503_13_gram123_right.bind (run row17503Orientation.signs 8 0x75a197a19041512050a8a98484a1a081) = box17503_13_gram125_run0 :=
  box17503_13_gram125_run0_eq

private def box17503_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram125_run0 0 0 8 10 (-138346814106351) false).map Grid.toRows)
private def box17503_13_gram125_left : Option (Grid 11) := box17503_13_gram125_leftRows.map Grid.ofRows
private theorem box17503_13_gram125_left_eq : splitChild? row17503Orientation.signs box17503_13_gram125_run0 0 0 8 10 (-138346814106351) false = box17503_13_gram125_left := by decide +kernel

private def box17503_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram125_run0 0 0 8 10 (-138346814106351) true).map Grid.toRows)
private def box17503_13_gram125_right : Option (Grid 11) := box17503_13_gram125_rightRows.map Grid.ofRows
private theorem box17503_13_gram125_right_eq : splitChild? row17503Orientation.signs box17503_13_gram125_run0 0 0 8 10 (-138346814106351) true = box17503_13_gram125_right := by decide +kernel

private def box17503_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram125_left.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a897a190a1512050a8a984918484a1a081))).map Grid.toRows)
private def box17503_13_gram126_run0 : Option (Grid 11) := box17503_13_gram126_run0Rows.map Grid.ofRows
private theorem box17503_13_gram126_run0_eq : (box17503_13_gram125_left.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a897a190a1512050a8a984918484a1a081)) = box17503_13_gram126_run0 := by decide +kernel

private def box17503_13_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a8))).map Grid.toRows)
private def box17503_13_gram126_run8 : Option (Grid 11) := box17503_13_gram126_run8Rows.map Grid.ofRows
private theorem box17503_13_gram126_run8_eq : (box17503_13_gram126_run0.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a8)) = box17503_13_gram126_run8 := by decide +kernel

private def box17503_13_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9))).map Grid.toRows)
private def box17503_13_gram126_run16 : Option (Grid 11) := box17503_13_gram126_run16Rows.map Grid.ofRows
private theorem box17503_13_gram126_run16_eq : (box17503_13_gram126_run8.bind (run row17503Orientation.signs 8 0x512021a950a851879276a092905287a192a172a1a25121a021a9)) = box17503_13_gram126_run16 := by decide +kernel

private def box17503_13_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram126_run16.bind (run row17503Orientation.signs 5 0x512021a950a851879276))).map Grid.toRows)
private def box17503_13_gram126_run24 : Option (Grid 11) := box17503_13_gram126_run24Rows.map Grid.ofRows
private theorem box17503_13_gram126_run24_eq : (box17503_13_gram126_run16.bind (run row17503Orientation.signs 5 0x512021a950a851879276)) = box17503_13_gram126_run24 := by decide +kernel

private theorem box17503_13_gram126_run : box17503_13_gram125_left.bind (run row17503Orientation.signs 29 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a897a190a1512050a8a984918484a1a081) = box17503_13_gram126_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a897a190a1512050a8a984918484a1a081 box17503_13_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a8 box17503_13_gram126_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a950a851879276a092905287a192a172a1a25121a021a9 box17503_13_gram126_run16_eq (box17503_13_gram126_run24_eq)))

def box17503_13_gram126 : Tree 11 := .close 29 0x512021a950a851879276a092905287a192a172a1a25121a021a9927687a5908450a275a172a1a25151a897a190a1512050a8a984918484a1a081
private theorem box17503_13_gram126_checked : box17503_13_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram126_run (by decide +kernel)

private def box17503_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram125_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a0879276708387a175a172a1a25151a8518787a3a381))).map Grid.toRows)
private def box17503_13_gram127_run0 : Option (Grid 11) := box17503_13_gram127_run0Rows.map Grid.ofRows
private theorem box17503_13_gram127_run0_eq : (box17503_13_gram125_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a0879276708387a175a172a1a25151a8518787a3a381)) = box17503_13_gram127_run0 := by decide +kernel

private def box17503_13_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram127_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a08792767083))).map Grid.toRows)
private def box17503_13_gram127_run8 : Option (Grid 11) := box17503_13_gram127_run8Rows.map Grid.ofRows
private theorem box17503_13_gram127_run8_eq : (box17503_13_gram127_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a08792767083)) = box17503_13_gram127_run8 := by decide +kernel

private def box17503_13_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram127_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a2))).map Grid.toRows)
private def box17503_13_gram127_run16 : Option (Grid 11) := box17503_13_gram127_run16Rows.map Grid.ofRows
private theorem box17503_13_gram127_run16_eq : (box17503_13_gram127_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0512021a95087927691a2)) = box17503_13_gram127_run16 := by decide +kernel

private def box17503_13_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram127_run16.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_13_gram127_run24 : Option (Grid 11) := box17503_13_gram127_run24Rows.map Grid.ofRows
private theorem box17503_13_gram127_run24_eq : (box17503_13_gram127_run16.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_13_gram127_run24 := by decide +kernel

private theorem box17503_13_gram127_run : box17503_13_gram125_right.bind (run row17503Orientation.signs 28 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a0879276708387a175a172a1a25151a8518787a3a381) = box17503_13_gram127_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a0879276708387a175a172a1a25151a8518787a3a381 box17503_13_gram127_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a08792767083 box17503_13_gram127_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a251a92121a0512021a95087927691a2 box17503_13_gram127_run16_eq (box17503_13_gram127_run24_eq)))

def box17503_13_gram127 : Tree 11 := .close 28 0x976297a192a172a1a251a92121a0512021a95087927691a275a172a1a25121a05187a0879276708387a175a172a1a25151a8518787a3a381
private theorem box17503_13_gram127_checked : box17503_13_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram127_run (by decide +kernel)

def box17503_13_gram125 : Tree 11 := .split 8 0x75a197a19041512050a8a98484a1a081 8 10 (-138346814106351) box17503_13_gram126 box17503_13_gram127
private theorem box17503_13_gram125_checked : box17503_13_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram125_run box17503_13_gram125_left_eq box17503_13_gram125_right_eq box17503_13_gram126_checked box17503_13_gram127_checked

def box17503_13_gram123 : Tree 11 := .split 18 0x50a8a07370a1a07370a1a041403170a84381a041403151a884a1a3814381a08184318031 1 10 (14568752610477) box17503_13_gram124 box17503_13_gram125
private theorem box17503_13_gram123_checked : box17503_13_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram123_run box17503_13_gram123_left_eq box17503_13_gram123_right_eq box17503_13_gram124_checked box17503_13_gram125_checked

def box17503_13_gram121 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (176191523173517) box17503_13_gram122 box17503_13_gram123
private theorem box17503_13_gram121_checked : box17503_13_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram120_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram121_run box17503_13_gram121_left_eq box17503_13_gram121_right_eq box17503_13_gram122_checked box17503_13_gram123_checked

private def box17503_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram120_right.bind (run row17503Orientation.signs 6 0x75a1518375a853a851a8a381))).map Grid.toRows)
private def box17503_13_gram128_run0 : Option (Grid 11) := box17503_13_gram128_run0Rows.map Grid.ofRows
private theorem box17503_13_gram128_run0_eq : (box17503_13_gram120_right.bind (run row17503Orientation.signs 6 0x75a1518375a853a851a8a381)) = box17503_13_gram128_run0 := by decide +kernel

private theorem box17503_13_gram128_run : box17503_13_gram120_right.bind (run row17503Orientation.signs 6 0x75a1518375a853a851a8a381) = box17503_13_gram128_run0 :=
  box17503_13_gram128_run0_eq

private def box17503_13_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram128_run0 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram128_left : Option (Grid 11) := box17503_13_gram128_leftRows.map Grid.ofRows
private theorem box17503_13_gram128_left_eq : splitChild? row17503Orientation.signs box17503_13_gram128_run0 0 0 1 8 (176191523173517) false = box17503_13_gram128_left := by decide +kernel

private def box17503_13_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram128_run0 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram128_right : Option (Grid 11) := box17503_13_gram128_rightRows.map Grid.ofRows
private theorem box17503_13_gram128_right_eq : splitChild? row17503Orientation.signs box17503_13_gram128_run0 0 0 1 8 (176191523173517) true = box17503_13_gram128_right := by decide +kernel

private def box17503_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram128_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a851a85187918487a384a1a38143818031))).map Grid.toRows)
private def box17503_13_gram129_run0 : Option (Grid 11) := box17503_13_gram129_run0Rows.map Grid.ofRows
private theorem box17503_13_gram129_run0_eq : (box17503_13_gram128_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a851a85187918487a384a1a38143818031)) = box17503_13_gram129_run0 := by decide +kernel

private def box17503_13_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram129_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a8))).map Grid.toRows)
private def box17503_13_gram129_run8 : Option (Grid 11) := box17503_13_gram129_run8Rows.map Grid.ofRows
private theorem box17503_13_gram129_run8_eq : (box17503_13_gram129_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a8)) = box17503_13_gram129_run8 := by decide +kernel

private def box17503_13_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram129_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a1))).map Grid.toRows)
private def box17503_13_gram129_run16 : Option (Grid 11) := box17503_13_gram129_run16Rows.map Grid.ofRows
private theorem box17503_13_gram129_run16_eq : (box17503_13_gram129_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a1)) = box17503_13_gram129_run16 := by decide +kernel

private def box17503_13_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram129_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980))).map Grid.toRows)
private def box17503_13_gram129_run24 : Option (Grid 11) := box17503_13_gram129_run24Rows.map Grid.ofRows
private theorem box17503_13_gram129_run24_eq : (box17503_13_gram129_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a980)) = box17503_13_gram129_run24 := by decide +kernel

private theorem box17503_13_gram129_run : box17503_13_gram128_left.bind (run row17503Orientation.signs 32 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a851a85187918487a384a1a38143818031) = box17503_13_gram129_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a851a85187918487a384a1a38143818031 box17503_13_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a8 box17503_13_gram129_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a1 box17503_13_gram129_run16_eq (box17503_13_gram129_run24_eq)))

def box17503_13_gram129 : Tree 11 := .close 32 0x9276976292a172a19781a25121a0a980a1875187a0879276a2857285708387a175a182a19781a25190418731403171a851a85187918487a384a1a38143818031
private theorem box17503_13_gram129_checked : box17503_13_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram129_run (by decide +kernel)

private def box17503_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram128_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a1438151a85187918487a384a1a38184318031))).map Grid.toRows)
private def box17503_13_gram130_run0 : Option (Grid 11) := box17503_13_gram130_run0Rows.map Grid.ofRows
private theorem box17503_13_gram130_run0_eq : (box17503_13_gram128_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a1438151a85187918487a384a1a38184318031)) = box17503_13_gram130_run0 := by decide +kernel

private def box17503_13_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram130_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a14381))).map Grid.toRows)
private def box17503_13_gram130_run8 : Option (Grid 11) := box17503_13_gram130_run8Rows.map Grid.ofRows
private theorem box17503_13_gram130_run8_eq : (box17503_13_gram130_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a14381)) = box17503_13_gram130_run8 := by decide +kernel

private def box17503_13_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram130_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a04140312150))).map Grid.toRows)
private def box17503_13_gram130_run16 : Option (Grid 11) := box17503_13_gram130_run16Rows.map Grid.ofRows
private theorem box17503_13_gram130_run16_eq : (box17503_13_gram130_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a04140312150)) = box17503_13_gram130_run16 := by decide +kernel

private def box17503_13_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram130_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980))).map Grid.toRows)
private def box17503_13_gram130_run24 : Option (Grid 11) := box17503_13_gram130_run24Rows.map Grid.ofRows
private theorem box17503_13_gram130_run24_eq : (box17503_13_gram130_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980)) = box17503_13_gram130_run24 := by decide +kernel

private def box17503_13_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram130_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a9809276))).map Grid.toRows)
private def box17503_13_gram130_run32 : Option (Grid 11) := box17503_13_gram130_run32Rows.map Grid.ofRows
private theorem box17503_13_gram130_run32_eq : (box17503_13_gram130_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a921972121a0a9809276)) = box17503_13_gram130_run32 := by decide +kernel

private def box17503_13_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram130_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_13_gram130_run40 : Option (Grid 11) := box17503_13_gram130_run40Rows.map Grid.ofRows
private theorem box17503_13_gram130_run40_eq : (box17503_13_gram130_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_13_gram130_run40 := by decide +kernel

private theorem box17503_13_gram130_run : box17503_13_gram128_right.bind (run row17503Orientation.signs 42 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a1438151a85187918487a384a1a38184318031) = box17503_13_gram130_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a1438151a85187918487a384a1a38184318031 box17503_13_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a14381 box17503_13_gram130_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a04140312150 box17503_13_gram130_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980 box17503_13_gram130_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a1a251a921972121a0a9809276 box17503_13_gram130_run32_eq (box17503_13_gram130_run40_eq)))))

def box17503_13_gram130 : Tree 11 := .close 42 0x976297a192a172a1a251a921972121a0a980927691a29052a25172519041502121a0a980927640a19781a2517251a041403121505187a08750877083a07387a175a1438151a85187918487a384a1a38184318031
private theorem box17503_13_gram130_checked : box17503_13_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram128_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram130_run (by decide +kernel)

def box17503_13_gram128 : Tree 11 := .split 6 0x75a1518375a853a851a8a381 1 8 (176191523173517) box17503_13_gram129 box17503_13_gram130
private theorem box17503_13_gram128_checked : box17503_13_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram120_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram128_run box17503_13_gram128_left_eq box17503_13_gram128_right_eq box17503_13_gram129_checked box17503_13_gram130_checked

def box17503_13_gram120 : Tree 11 := .split 1 0xa371 8 10 (-125969007956764) box17503_13_gram121 box17503_13_gram128
theorem box17503_13_gram120_checked : box17503_13_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram119_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram120_run box17503_13_gram120_left_eq box17503_13_gram120_right_eq box17503_13_gram121_checked box17503_13_gram128_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
